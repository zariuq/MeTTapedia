module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

/-!
# Replaying completed class matching with more comparison evidence

An extension may answer previously open comparisons. It must preserve
completed decisions, the name traversal, and grounded matching hooks.
Every reached read contributing to a completed word is itself completed.
Thus extension preserves both the ordered word and the reads of a
completed query, without licensing replay of an unfinished one.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation.Replay

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)

def Ready {A : Type} (query : Query (Option A)) : Prop :=
  ∀ (read : Request → Reply) (word : A), (run read query).answer = some word →
    ∀ observed ∈ (run read query).reads, ∃ reached, observed.2 = some reached

namespace Ready

theorem pure {A : Type} (answer : Option A) : Ready (Program.pure answer : Query (Option A)) := by
  simp [Ready,run]

theorem ask (key : Request) : Ready (RawBindingReconciliation.ask key) := by
  intro read word complete item inside
  simp only [RawBindingReconciliation.ask,run,List.mem_singleton] at inside
  subst item
  exact ⟨word,complete⟩

theorem map {A B : Type} {query : Query (Option A)} (ready : Ready query) (f : A → B) :
    Ready (Mettapedia.Machines.ReadOnlyQuery.map (Option.map f) query) := by
  intro read out complete item inside
  simp only [run_map] at complete inside
  obtain ⟨first,available,_⟩ := Option.map_eq_some_iff.mp complete
  exact ready read first available item inside

theorem thenChecked {A B : Type} {query : Query (Option A)} {next : A → Query (Option B)}
    (first : Ready query) (rest : ∀ value, Ready (next value)) : Ready (continueWith query next) := by
  intro read out complete
  cases seen : (run read query).answer with
  | none => simp [continueWith,run_bind,run,seen] at complete
  | some value =>
    have done : (run read (next value)).answer = some out := by
      simpa only [continueWith,run_bind,seen] using complete
    intro item inside
    have whereRead : item ∈ (run read query).reads ++ (run read (next value)).reads := by
      simpa only [continueWith,run_bind,seen] using inside
    rcases List.mem_append.mp whereRead with producer | continuation
    · exact first read value seen item producer
    · exact rest value read out done item continuation

theorem traverse {A B : Type} (items : List A) (next : A → Query (Option (List B)))
    (checked : ∀ item, Ready (next item)) : Ready (traverseWord items next) := by
  induction items with
  | nil => exact pure _
  | cons item rest ih => exact (checked item).thenChecked fun head => ih.map (head ++ ·)

theorem fold {A B : Type} (items : List A) (initial : B) (next : B → A → Query (Option B))
    (checked : ∀ state item, Ready (next state item)) : Ready (foldWord items initial next) := by
  induction items generalizing initial with
  | nil => exact pure _
  | cons item rest ih => exact (checked initial item).thenChecked fun after => ih after

end Ready

private theorem reconcile_ready (frame : Frame) (left right : Value) : Ready (reconcile frame left right) :=
  (Ready.ask _).thenChecked (fun items => Ready.traverse items _ (fun _ => Ready.ask _))

private theorem edit_ready (profile : Profile) (frame : Frame) (edit : Edit) : Ready (editBody profile frame edit) := by
  cases edit <;> simp only [editBody]
  all_goals repeat' first | exact Ready.pure _ | exact reconcile_ready _ _ _ | split

theorem body_ready (profile : Profile) (request : Request) : Ready (body profile request) := by
  cases request with
  | atoms left right =>
    cases left <;> cases right <;> simp only [body,AnnotatedRawMatching.structuralBody]
    all_goals first | exact Ready.pure _ | split <;> first | exact Ready.ask _ | exact Ready.pure _
  | lists left right seeds =>
    cases left <;> cases right <;> simp only [body]
    all_goals try exact Ready.pure _
    exact (Ready.ask _).thenChecked (fun sub =>
      (Ready.traverse sub _ (fun _ => Ready.traverse seeds _ (fun _ => Ready.ask _))).thenChecked
        (fun _ => Ready.ask _))
  | merge left right =>
    simp only [body]
    split
    · exact Ready.pure _
    · split
      · exact Ready.pure _
      · exact Ready.fold _ _ _ (fun seeds _ => Ready.traverse seeds _ (fun _ => Ready.ask _))
  | edit frame changeBinding => exact edit_ready profile frame changeBinding

structure Extends (before after : Profile) : Prop where
  scan : after.scan = before.scan
  hooks : after.matchGrounded = before.matchGrounded
  known : ∀ left right answer, before.sameAtom left right = some answer → after.sameAtom left right = some answer

theorem extends_snapshot_history (profile : Profile) (ordinary : RawBindingSnapshots.Equality.GroundDecision)
    (before suffix : RawBindingSnapshots.Store) (depth extra : Nat) :
    Extends (profile.atSnapshots ordinary before depth) (profile.atSnapshots ordinary (before ++ suffix) (depth + extra)) :=
  ⟨rfl,rfl,fun left right _ ready => RawBindingSnapshots.Equality.finished_decision_stable ordinary before suffix depth extra
    (.values left right) ready⟩

private theorem ground_pair_replays {before after : Profile} (extension : Extends before after)
    (left right : GroundedValue) {word : List Frame}
    (ready : groundedBody before (.grounded left) (.grounded right) = some word) :
    groundedBody after (.grounded left) (.grounded right) = groundedBody before (.grounded left) (.grounded right) := by
  simp only [groundedBody] at ready ⊢
  rw [extension.hooks]
  cases first : before.matchGrounded left (.grounded right) with
  | some results => rfl
  | none =>
    cases second : before.matchGrounded right (.grounded left) with
    | some results => rfl
    | none =>
      cases decision : before.sameAtom (.grounded left) (.grounded right) with
      | none => simp [first,second,decision] at ready
      | some answer => rw [extension.known _ _ _ decision]

private theorem edit_replays {before after : Profile} (extension : Extends before after)
    (read : Request → Reply) (frame : Frame) (edit : Edit) {word : List Frame}
    (ready : (run read (editBody before frame edit)).answer = some word) :
    editBody after frame edit = editBody before frame edit := by
  cases edit with
  | binding name value =>
    cases found : classOf frame name with
    | none => simp [editBody,found]
    | some group =>
      cases stored : group.payload with
      | none => simp [editBody,found,stored]
      | some prior =>
        cases compared : before.sameAtom prior value with
        | none => simp [editBody,found,stored,compared,run] at ready
        | some answer => simp [editBody,found,stored,compared,extension.known _ _ _ compared]
  | equality first second =>
    cases l : classOf frame first <;> cases r : classOf frame second
    all_goals try solve | simp [editBody,l,r]
    rename_i left right
    by_cases joined : second ∈ left.members
    · simp [editBody,l,r,joined]
    · cases lp : left.payload <;> cases rp : right.payload
      all_goals try solve | simp [editBody,l,r,joined,lp,rp]
      rename_i a b
      cases compared : before.sameAtom a b with
      | none => simp [editBody,l,r,joined,lp,rp,compared,run] at ready
      | some answer => simp [editBody,l,r,joined,lp,rp,compared,extension.known _ _ _ compared]

private theorem body_replays {before after : Profile} (extension : Extends before after)
    (read : Request → Reply) (request : Request) {word : List Frame}
    (ready : (run read (body before request)).answer = some word) :
    body after request = body before request := by
  cases request with
  | atoms left right =>
    cases left <;> cases right <;> simp only [body,AnnotatedRawMatching.structuralBody] at ready ⊢
    all_goals try solve | rfl | simp [groundedBody,extension.hooks]
    exact congrArg Program.pure (ground_pair_replays extension _ _ ready)
  | lists left right seeds => cases left <;> cases right <;> rfl
  | merge left right => simp [body,mergeEdits,extension.scan]
  | edit frame changeBinding => exact edit_replays extension read frame changeBinding ready

theorem completed_evaluation_replays {before after : Profile} (extension : Extends before after)
    (depth extra : Nat) (request : Request) {word : List Frame}
    (ready : evaluate before depth request = some word) : evaluate after (depth + extra) request = some word := by
  induction depth generalizing request word with
  | zero => cases ready
  | succ depth ih =>
    rw [Nat.succ_add,evaluate,body_replays extension (evaluate before depth) request ready]
    have same : run (evaluate after (depth + extra)) (body before request) =
        run (evaluate before depth) (body before request) := by
      apply run_eq_of_agrees
      intro item inside
      obtain ⟨reached,done⟩ := body_ready before request _ word ready item inside
      exact (ih item.1 ((run_agrees _ _ item inside).trans done)).trans done.symm
    rw [same]
    exact ready

theorem completed_query_replays {A : Type} {before after : Profile} (extension : Extends before after)
    (depth extra : Nat) {query : Query (Option A)} (checked : Ready query) {answer : A}
    (ready : (run (evaluate before depth) query).answer = some answer) :
    run (evaluate after (depth + extra)) query = run (evaluate before depth) query := by
  apply run_eq_of_agrees
  intro read present
  obtain ⟨word,done⟩ := checked _ _ ready read present
  exact (completed_evaluation_replays extension depth extra read.1 ((run_agrees _ _ read present).trans done)).trans done.symm

theorem completed_evaluation_covered (profile : Profile) (depth : Nat) (request : Request) {word : List Frame}
    (ready : evaluate profile depth request = some word) : covered profile depth request = true := by
  induction depth generalizing request word with
  | zero => cases ready
  | succ depth ih =>
    change (run (evaluate profile depth) (body profile request)).reads.all
      (fun read => covered profile depth read.1) = true
    apply List.all_eq_true.mpr
    intro read present
    obtain ⟨value,done⟩ := body_ready profile request _ word ready read present
    exact ih read.1 ((run_agrees _ _ read present).trans done)

theorem completed_query_covered {A : Type} (profile : Profile) (depth : Nat) {query : Query (Option A)}
    (checked : Ready query) {answer : A} (ready : (run (evaluate profile depth) query).answer = some answer) :
    queryCovered profile depth query = true := by
  apply List.all_eq_true.mpr
  intro read present
  obtain ⟨word,done⟩ := checked _ _ ready read present
  exact completed_evaluation_covered profile depth read.1 ((run_agrees _ _ read present).trans done)

#print axioms body_ready
#print axioms extends_snapshot_history
#print axioms completed_evaluation_replays
#print axioms completed_query_replays
#print axioms completed_query_covered

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation.Replay
