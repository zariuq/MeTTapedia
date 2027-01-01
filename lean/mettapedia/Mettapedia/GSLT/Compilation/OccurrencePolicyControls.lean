module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
public meta import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence
public meta import Mettapedia.OSLF.MeTTaIL.LinearCongruence
public import Mettapedia.GSLT.Control.StagedOccurrenceMenus
public meta import Mettapedia.GSLT.Control.StagedOccurrenceMenus
public import Mettapedia.GSLT.Core.BranchingTemporal
public meta import Mettapedia.GSLT.Core.BranchingTemporal
public import Mettapedia.GSLT.Core.PathObservations
public meta import Mettapedia.GSLT.Core.PathObservations
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.PremiseSelection
public meta import Mettapedia.GSLT.Compilation.PrivateCalls.Source.PremiseSelection
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionControls
public meta import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionControls
public import Mettapedia.GSLT.Control.FairOccurrenceEnumeration
public meta import Mettapedia.GSLT.Control.FairOccurrenceEnumeration

/-!
# Selection in rho, private premise returns, and authored search

The controls select exact send occurrences, accept different proofs at
two ports of a shared premise, and change permission after an actual
self-loop. In each case erasing a firing's identity or history changes
what a policy can express.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.OccurrencePolicyControls

open Quiver
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open HistoryResolver
open Control.FairOccurrenceEnumeration (Status prefixAnswers status)
open EvaluationPremiseMachine (Admitted requests? run run_iff table)
open Correctness.ScopedOccurrences (Subject)
open Correctness.ScopedSearch (steps completeAt steps_complete)
open scoped LanguageDef.ModuleSource.ComputedViews

open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/BranchingPremises.module"
#module_file "../../../../../metta/gslt/examples/evaluation/FairAlternatives.module"
#module_tree "../../../../../metta/gslt/examples/evaluation/RecursiveProofChoices.module" as Recursion

def node (tag : String) : Pattern := .apply tag []

private def ruleName (l : LanguageDef.Source) : Witness → Option String
  | .rule index .. => (l.rewrites[index]?).map (·.name)
  | _ => none

section Premises

open PrivateCalls.Source.RootCalls (Answer ReplyHistory scanSelecting)

private def premiseNames (l : LanguageDef.Source) : Witness → List String
  | .rule _ _ proofs => proofs.filterMap fun
    | .premiseStep proof .. => ruleName l proof
    | _ => none
  | _ => []

private def premiseSelections (permit : LanguageDef.Source → ReplyHistory → Answer → Bool)
    (firstOnly : Bool := false) :
    Option (List (List String × Pattern) × List String) := do
  let l ← BranchingPremises.language.toOption
  let call := fun term =>
    let replies := steps .empty l 1 term
    if firstOnly then replies.take 1 else replies
  let leaf := node "Leaf"
  let found := scanSelecting (table l) call (fun _ history _ answer => permit l history answer)
    (.apply "Both" [leaf, leaf])
  return (found.map fun (w, answer) => (premiseNames l w, answer),
    (call leaf).filterMap fun entry => ruleName l entry.1)

private def ok := Pattern.apply "Result" [node "Ok"]
private def sharedReplies := ["First", "Second", "Third"]

private def byPort (preferred : List String) (l : LanguageDef.Source) (history : ReplyHistory)
    (answer : Answer) : Bool :=
  ruleName l answer.1 == preferred[history.length]?

private def differentRule (l : LanguageDef.Source) (history : ReplyHistory) (answer : Answer) : Bool :=
  !history.any (fun (_, prior) => ruleName l prior.1 == ruleName l answer.1)

#guard premiseSelections (fun _ _ _ => true) == some
  ([ (["First", "First"], ok), (["First", "Second"], ok),
     (["Second", "First"], ok), (["Second", "Second"], ok),
     (["Third", "Third"], .apply "Result" [node "Other"]) ], sharedReplies)
#guard premiseSelections (byPort ["First", "Second"]) ==
  some ([(["First", "Second"], ok)], sharedReplies)
#guard premiseSelections (byPort ["Second", "First"]) ==
  some ([(["Second", "First"], ok)], sharedReplies)
#guard premiseSelections (byPort ["First", "Third"]) == some ([], sharedReplies)
#guard premiseSelections (byPort ["First", "Second"]) true == some ([], ["First"])
#guard premiseSelections differentRule == some
  ([(["First", "Second"], ok), (["Second", "First"], ok)], sharedReplies)

end Premises

section Search

open Core.BranchingTemporal (BranchingSystem Scheduler)

private def rootMenu (l : LanguageDef.Source) (ready : Admitted l) (simple : LinearCongruence.enabled l) :
    {menu : Menu (Subject l) // ∀ s e, e ∈ menu s} := by
  have agree (s t : Pattern) (w : Witness) :=
    LinearCongruence.witness_iff Engine.RelationEnv.empty (s := s) (t := t) (w := w)
      (LinearCongruence.profile simple) (LinearCongruence.enabled_iff.mp simple).2
  refine ⟨fun s => ((run (table l) s.term).attach).map fun ⟨⟨w,t⟩,found⟩ =>
    ⟨⟨t⟩, ⟨w, ((run_iff l .empty ready s.term t w).trans (agree ..)).mp found⟩⟩, ?_⟩
  rintro ⟨s⟩ ⟨⟨t⟩, ⟨w, valid⟩⟩
  let entry : {a // a ∈ run (table l) s} :=
    ⟨(w,t), ((run_iff l .empty ready s t w).trans (agree ..)).mpr valid⟩
  exact List.mem_map.mpr ⟨entry, List.mem_attach .., rfl⟩

private def fair : LanguageDef.Source := module_language_view% FairAlternatives.language.toOption

private theorem fairChecked :
    FairAlternatives.language.toOption = some fair ∧
    (∀ r ∈ fair.rewrites, (requests? r).isSome) ∧ LinearCongruence.enabled fair := by
  decide +kernel

private def observeSearch {A : Type} (loopOnce : Bool)
    (observe : {l : LanguageDef.Source} → (start : Subject l) →
      BranchingSystem (Prefix start) (List String) → A) : Option A := do
  let start : Subject fair := ⟨node "Start"⟩
  let permit : Permission start := fun past _ => !loopOnce || past.length < 2
  let report : Prefix start → Option (List String) := fun q =>
    if q.1.term == node "Answer" then
      some (q.2.observations (V := Subject fair) (fun edge => (ruleName fair (Subtype.val edge)).toList))
    else none
  return observe start ⟨report, successors (rootMenu fair fairChecked.2.1 fairChecked.2.2).val permit⟩

private def search (loopOnce : Bool) (rounds : Nat) : Option (List (List String) × Status) :=
  observeSearch loopOnce fun start system =>
    let seed : List (Prefix start) := [⟨start, .nil⟩]
    (prefixAnswers system.successors system.emit seed rounds, status system.successors seed rounds)

private def scheduledSearch (fifo : Bool) (ticks : Nat) : Option (List (List String)) :=
  observeSearch false fun start system =>
    let scheduler := if fifo then Scheduler.breadthFirst else Scheduler.depthFirst
    let result := Core.BranchingTemporal.run system scheduler ticks
      (Core.BranchingTemporal.initial [⟨start, .nil⟩])
    result.events.map (·.value)

#guard search false 1 = some ([], .pending)
#guard search false 2 = some ([["Second"], ["Third"]], .pending)
#guard search false 5 = some ([["Second"], ["Third"]], .pending)
#guard search true 2 = some ([["Second"], ["Third"]], .pending)
#guard search true 3 = some ([["Second"], ["Third"]], .complete)
#guard scheduledSearch true 5 == some [["Second"], ["Third"]]
#guard scheduledSearch false 40 == some []

private def proofReports (l : LanguageDef.Source) {start : Subject l} (q : Prefix start) :
    List (List (String × Nat)) :=
  if q.1.term == node "Ok" then
    [q.2.observations (V := Subject l) fun edge =>
      let w := Subtype.val edge
      (ruleName l w).toList.map fun tag => (tag, w.depth)]
  else []

private def stagedSearch (l : LanguageDef.Source) (approval : Nat) (start : Subject l) :
    Discovery start (List (String × Nat)) where
  menu := Correctness.ScopedOccurrences.menu []
  permit := fun stage {_ _} _ _ => decide (approval ≤ stage)
  publish _ := proofReports l
  menu_mono s le := Correctness.ScopedOccurrences.stable s le
  permit_mono := by
    intro i j _ _ _ _ le ready
    have allowed : approval ≤ i := of_decide_eq_true ready
    exact decide_eq_true (allowed.trans le)
  publish_mono _ _ := fun _ h => h

private theorem stagedSearch_realizes (l : LanguageDef.Source) (approval : Nat) (start : Subject l)
    (q : Prefix start) (out : List (String × Nat)) :
    out ∈ proofReports l q ↔ ∃ n, ∀ k ≥ n, (q, out) ∈ (stagedSearch l approval start).reportsAt k := by
  let policy : Policy start (List (String × Nat)) :=
    ⟨fun _ _ => True, fun path o => o ∈ proofReports l ⟨_, path⟩⟩
  have allLive {s : Subject l} (path : Path start s) : policy.Live path := by
    induction path with
    | nil => trivial
    | cons past edge ih => exact ⟨ih, trivial⟩
  have reports : out ∈ proofReports l q ↔ policy.Reports q.2 out :=
    ⟨fun found => ⟨allLive q.2, found⟩, And.right⟩
  refine reports.trans ((stagedSearch l approval start).realizes policy ?_ ?_ ?_)
  · intro _ _ _ e _
    exact Correctness.ScopedOccurrences.eventual [] e
  · intro _ _ _ _
    exact ⟨fun _ => ⟨approval, decide_eq_true le_rfl⟩, fun _ => trivial⟩
  · intro _ _
    exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

def recursiveLanguage : LanguageDef.Source := module_language_view% Recursion.language.toOption
def recursiveSource : Pattern := .apply "Wrap" [node "Ok"]

private theorem recursiveLanguage_checked : Recursion.language.toOption = some recursiveLanguage := by
  decide +kernel

private def recursiveWitness : Nat → Witness
  | 0 => .rule 1 [] []
  | n + 1 => .rule 0 [("x", node "Ok")]
    [.premiseStep (recursiveWitness n) (node "Ok") [("y", node "Ok")]
      [("y", node "Ok"), ("x", node "Ok")]]

private theorem recursiveWitness_valid (n : Nat) (mode : Inputs := .schematic) :
    Inputs.StepValid mode .empty recursiveLanguage recursiveSource (recursiveWitness n) (node "Ok") := by
  induction n with
  | zero => cases mode <;> exact .rule rfl (by decide +kernel) (.nil []) rfl
  | succ n ih =>
    cases mode <;> refine .rule (final := [("y", node "Ok"), ("x", node "Ok")])
      rfl (by decide +kernel) (.cons ?_ (.nil _)) rfl
    all_goals exact .step rfl rfl ih (by decide +kernel) rfl

private theorem recursiveWitness_depth (n : Nat) : (recursiveWitness n).depth = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [recursiveWitness, Witness.depth, Witness.depthList, ih]

theorem recursiveProofs_unbounded (n : Nat) :
    ∃ l w, Recursion.language.toOption = some l ∧
      StepValid .empty l recursiveSource w (node "Ok") ∧ n < w.depth :=
  ⟨recursiveLanguage, recursiveWitness n, recursiveLanguage_checked, recursiveWitness_valid n,
    by simpa only [recursiveWitness_depth] using Nat.lt_succ_self n⟩

theorem recursiveProofs_stay_open (n : Nat) :
    enough .empty recursiveLanguage n recursiveSource = false := by
  cases closed : enough .empty recursiveLanguage n recursiveSource with
  | false => rfl
  | true =>
    have bound := depth_le_of_enough closed (recursiveWitness_valid n .literal)
    rw [recursiveWitness_depth] at bound
    exact (Nat.not_succ_le_self n bound).elim

/-- This authored root has no finite menu of all its proof occurrences. -/
theorem recursiveProofs_no_finite_menu (answers : List (Witness × Pattern)) :
    ¬ ∀ w v, StepValid .empty recursiveLanguage recursiveSource w v → (w,v) ∈ answers := by
  intro covers
  have bounded (numbers : List Nat) (k : Nat) (member : k ∈ numbers) :
      k ≤ numbers.foldr max 0 := by
    induction numbers with
    | nil => cases member
    | cons hd rest ih =>
      rcases List.mem_cons.mp member with rfl | inRest
      · exact Nat.le_max_left ..
      · exact (ih inRest).trans (Nat.le_max_right ..)
  let depths := answers.map (fun entry => entry.1.depth)
  let limit := depths.foldr max 0
  have seen : (recursiveWitness limit).depth ∈ depths :=
    List.mem_map.mpr ⟨_,covers _ _ (recursiveWitness_valid limit),rfl⟩
  have fit : (recursiveWitness limit).depth ≤ limit := bounded depths _ seen
  rw [recursiveWitness_depth] at fit
  exact Nat.not_succ_le_self _ fit

theorem recursiveSearch_stays_open (n : Nat) :
    completeAt .empty recursiveLanguage n recursiveSource = false := by
  cases h : completeAt .empty recursiveLanguage n recursiveSource with
  | false => rfl
  | true =>
    exact (recursiveProofs_no_finite_menu _ (fun _ _ ok => steps_complete .empty _ h ok)).elim

private def discoveredProofs (work approval : Nat) :
    Option (List (List (String × Nat)) × Option String × Bool) := do
  let l ← Recursion.language.toOption
  let start : Subject l := ⟨recursiveSource⟩
  let staged := stagedSearch l approval start
  return ((staged.reportsAt work).map Prod.snd,
    ((steps .empty l work start.term).head?).bind fun pair => ruleName l pair.1,
    completeAt .empty l work start.term)

-- A checked witness is available while an earlier rule still has open
-- premises. The stage ordering is distinct from source rule priority.
#guard discoveredProofs 0 0 == some ([], none, false)
#guard discoveredProofs 1 0 == some ([[("Base", 1)]], some "Base", false)
#guard discoveredProofs 2 0 == some ([[("Base", 1)], [("Again", 2)]], some "Again", false)
#guard discoveredProofs 1 2 == some ([], some "Base", false)
#guard discoveredProofs 3 2 ==
  some ([[("Base", 1)], [("Again", 2)], [("Again", 3)]], some "Again", false)

/-- A new search level reports a different proof of the same result.
Two cuts of the same search preserve the original order of discovery. -/
private def resumedProofs : List (List Nat) :=
  let start : Subject recursiveLanguage := ⟨recursiveSource⟩
  let first := (Correctness.ScopedOccurrences.Cursor.start [] start).next
  let second := first.next
  [first.rows,first.batch,second.batch,(first.resume 2).rows].map fun rows =>
    rows.map fun r => r.1.depth

#guard resumedProofs == [[1],[2],[3],[1,2,3]]

private def closedProofs : List (List String) :=
  let start : Subject fair := ⟨node "Start"⟩
  let first := (Correctness.ScopedOccurrences.Cursor.start [] start).next
  [first.rows, first.batch, (first.resume 2).rows].map fun rows =>
    rows.filterMap fun r => ruleName fair r.1

#guard closedProofs == [["First","Second","Third"],[],["First","Second","Third"]]

#print axioms stagedSearch_realizes
#print axioms recursiveProofs_unbounded
#print axioms recursiveProofs_no_finite_menu
#print axioms recursiveSearch_stays_open

end Search

section Rho

open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open CanonicalBag (Bag toProcess)
open CanonicalReactionOccurrences (Firing)
open CanonicalReactionOccurrences.Enumeration (firings mem_firings)
open CanonicalReactionControls (duplicates)

local instance : Quiver Bag where
  Hom s t := {f : Firing s // f.target = t}

private def rhoMenu : {menu : Menu Bag // ∀ s e, e ∈ menu s} := by
  refine ⟨fun s => (firings s).map fun f => ⟨f.target, ⟨f, rfl⟩⟩, ?_⟩
  rintro s ⟨t, ⟨f, rfl⟩⟩
  exact List.mem_map.mpr ⟨f, mem_firings s f, rfl⟩

private def communications (sender : Option Nat) : List (List Nat × Pattern) :=
  let permit : Permission duplicates := fun _ edge =>
    sender.all (· == (Subtype.val edge).outputIndex.val)
  let report : Prefix duplicates → Option (List Nat × Pattern) := fun q =>
    if q.2.length = 1 then
      some (q.2.observations (V := Bag) (fun edge => [(Subtype.val edge).outputIndex.val]),
        (toProcess q.1).1)
    else none
  prefixAnswers (successors rhoMenu.val permit) report [⟨duplicates, .nil⟩] 2

#guard (communications none).map Prod.fst == [[0], [1]]
#guard (communications (some 0)).map Prod.fst == [[0]]
#guard (communications (some 1)).map Prod.fst == [[1]]
#guard (communications (some 2)).isEmpty
#guard ((communications (some 0)).map Prod.snd) == ((communications (some 1)).map Prod.snd)

end Rho

end Mettapedia.GSLT.Compilation.OccurrencePolicyControls
