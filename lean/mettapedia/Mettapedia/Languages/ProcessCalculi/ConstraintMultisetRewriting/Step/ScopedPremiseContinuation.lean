module

public import Mettapedia.Machines.VersionedValidation.Publication
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Find

/-!
# A continuation with live scoped premises

This interprets an ordered sequence of already witnessed local premises.
It does not choose answers, interpret a guest language, or allocate a
runtime frame. Each continuation can mention the actual earlier witness.
A pause retains that continuation and the lexical scopes whose evidence
it still borrows. Reopening the same handle at a new generation (or with
the wrong telescope) cannot resume the old continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation

open Mettapedia.Machines.VersionedValidation.Publication (Owner)

universe c j u v
variable {C : Type c}

structure Scope (C : Type c) where
  owner : Owner
  telescope : C

/-- The live logical opening at each handle: its generation and telescope.
This is not a map to heap objects or a version of the entire world. -/
abbrev OpenScopes (C : Type c) := Nat → Option (Nat × C)

def Scope.live [DecidableEq C] (scope : Scope C) (world : OpenScopes C) : Bool :=
  decide (world scope.owner.handle = some (scope.owner.generation, scope.telescope))

/-- Closed openings keep their last generation but lend no telescope. -/
structure Openings (C : Type c) where
  generation : Nat → Nat
  active : Nat → Option (C)

namespace Openings

def empty : Openings C := ⟨fun _ => 0, fun _ => none⟩

def read (openings : Openings C) : OpenScopes C := fun handle =>
  (openings.active handle).map (fun ctx => (openings.generation handle, ctx))

def opened (entry : Openings C) (handle : Nat) (ctx : C) : Scope C :=
  ⟨⟨handle, entry.generation handle + 1⟩, ctx⟩

def enter (entry : Openings C) (handle : Nat) (ctx : C) : Openings C :=
  ⟨Function.update entry.generation handle (entry.generation handle + 1),
   Function.update entry.active handle (some ctx)⟩

/-- Exit cannot release a newer opening at the same handle. -/
def exit (entry : Openings C) (owner : Owner) : Openings C :=
  if entry.generation owner.handle = owner.generation then
    {entry with active := Function.update entry.active owner.handle none}
  else entry

theorem fresh_is_live [DecidableEq C] (entry : Openings C) (handle : Nat) (ctx : C) :
    (entry.opened handle ctx).live (entry.enter handle ctx).read = true := by
  simp [Scope.live, opened, read, enter]

theorem enter_preserves_other [DecidableEq C] (entry : Openings C) (handle : Nat)
    (ctx : C) (held : Scope C) (other : held.owner.handle ≠ handle) :
    held.live (entry.enter handle ctx).read = held.live entry.read := by
  simp [Scope.live, read, enter, Function.update_of_ne other]

theorem exit_preserves_generation (entry : Openings C) (owner : Owner) :
    (entry.exit owner).generation = entry.generation := by
  unfold exit
  split <;> rfl

theorem reopened_is_not_old [DecidableEq C] (entry : Openings C) (old : Scope C)
    (current : old.owner.generation = entry.generation old.owner.handle)
    (ctx : C) :
    old.live ((entry.exit old.owner).enter old.owner.handle ctx).read = false := by
  have different : entry.generation old.owner.handle + 1 ≠ old.owner.generation := by omega
  simp [Scope.live, read, enter, exit_preserves_generation, different]

/-- Opening and closing are the world transitions of the logical
registry. Restoring an old continuation does not restore this registry. -/
inductive Evolution : Openings C → Openings C → Prop where
  | enter (state : Openings C) (handle : Nat) (context : C) :
      Evolution state (state.enter handle context)
  | exit (state : Openings C) (owner : Owner) : Evolution state (state.exit owner)

theorem generation_monotone {before after : Openings C}
    (history : Relation.ReflTransGen Evolution before after) (handle : Nat) :
    before.generation handle ≤ after.generation handle := by
  induction history with
  | refl => exact Nat.le_refl _
  | tail previous edge ih =>
    apply Nat.le_trans ih
    cases edge with
    | exit owner => simp only [exit_preserves_generation, Nat.le_refl]
    | enter changed context =>
      by_cases same : handle = changed
      · subst changed; simp [enter]
      · simp [enter, Function.update_of_ne same]

/-- A superseded opening cannot return in any later registry state,
even if the same handle eventually contains the identical context. -/
theorem superseded_never_live [DecidableEq C] {before after : Openings C} (scope : Scope C)
    (superseded : scope.owner.generation < before.generation scope.owner.handle)
    (history : Relation.ReflTransGen Evolution before after) : scope.live after.read = false := by
  have older := Nat.lt_of_lt_of_le superseded (generation_monotone history scope.owner.handle)
  cases signed : after.active scope.owner.handle with
  | none => simp [Scope.live, read, signed]
  | some context =>
    have unequal : after.generation scope.owner.handle ≠ scope.owner.generation := Nat.ne_of_gt older
    simp [Scope.live, read, signed, unequal]

end Openings

/-- A judgment and its proof-relevant evidence in a particular context.
The context may be a telescope or a proof context with several distinct
assumption families. -/
structure Judgments where
  Context : Type c
  Claim : Context → Type j
  Witness : {Γ : Context} → Claim Γ → Type u

inductive Agenda (F : Judgments.{c, j, u}) (Answer : Type v) : Type (max c j u v) where
  | finish (value : Answer) : Agenda F Answer
  | use {Γ : F.Context} {claim : F.Claim Γ} (owner : Owner)
      (witness : F.Witness claim) (next : F.Witness claim → Agenda F Answer) :
      Agenda F Answer

variable {F : Judgments.{c, j, u}} {Answer : Type v}

/-- Opening checks along the supplied witness chain. A run with less
fuel may check only a prefix; this list is not a trace of that run. -/
def Agenda.openings : Agenda F Answer → List (Scope F.Context)
  | .finish _ => []
  | .use (Γ := Γ) owner witness next => ⟨owner, Γ⟩ :: openings (next witness)
termination_by structural agenda => agenda

/-- Read the conclusion of an already supplied finite derivation. This
does not check ownership of any opening or perform a world effect. -/
def Agenda.conclusion : Agenda F Answer → Answer
  | .finish answer => answer
  | .use _ witness next => conclusion (next witness)
termination_by structural agenda => agenda

/-- The selected premise judgments, in order, before forgetting their
contexts and the argument supplied to each continuation. -/
def Agenda.requests : Agenda F Answer → List ((Γ : F.Context) × F.Claim Γ)
  | .finish _ => []
  | .use (Γ := Γ) (claim := claim) _ witness next => ⟨Γ, claim⟩ :: requests (next witness)
termination_by structural agenda => agenda

structure Pending (F : Judgments.{c, j, u}) (Answer : Type v) where
  retained : List (Scope F.Context)
  next : Agenda F Answer

inductive Progress (F : Judgments.{c, j, u}) (Answer : Type v) where
  | finished (value : Answer)
  | paused (at_ : Pending F Answer)
  | expired (scope : Scope F.Context)

def firstExpired [DecidableEq F.Context] (world : OpenScopes F.Context)
    (pending : Pending F Answer) : Option (Scope F.Context) :=
  pending.retained.find? (fun scope => !scope.live world)

/-- Fuel here counts only the accepted premise uses, not the discovery
of a witness or the cost of checking it. Completion is an explicit
constructor and never follows merely from running out of fuel. -/
def run [DecidableEq F.Context] (world : OpenScopes F.Context) :
    Nat → Pending F Answer → Progress F Answer
  | fuel, pending =>
      match firstExpired world pending with
      | some scope => .expired scope
      | none =>
        match pending.next with
        | .finish answer => .finished answer
        | .use (Γ := Γ) owner witness next =>
          match fuel with
          | 0 => .paused pending
          | fuel + 1 =>
            let scope : Scope F.Context := ⟨owner, Γ⟩
            if scope.live world then
              run world fuel ⟨scope :: pending.retained, next witness⟩
            else .expired scope
termination_by structural fuel _ => fuel

/-- Only a pause can be resumed. In particular a refusal or a completed
result is not repeated by supplying more fuel. -/
def resume [DecidableEq F.Context] (world : OpenScopes F.Context) (fuel : Nat) :
    Progress F Answer → Progress F Answer
  | .paused pending => run world fuel pending
  | .finished answer => .finished answer
  | .expired scope => .expired scope

/-- Splitting the work at a pause preserves the actual dependent
continuation and its verdict at the same live openings. -/
theorem run_split [DecidableEq F.Context] (world : OpenScopes F.Context) (first more : Nat)
    (pending : Pending F Answer) :
    run world (first + more) pending = resume world more (run world first pending) := by
  induction first generalizing pending with
  | zero =>
      cases old : firstExpired world pending with
      | some scope => simp [run, old, resume]
      | none =>
        cases work : pending.next with
        | finish answer => simp [run, old, work, resume]
        | use owner witness next =>
            have paused : run world 0 pending = .paused pending := by simp [run, old, work]
            simp only [Nat.zero_add, paused, resume]
  | succ first ih =>
      cases old : firstExpired world pending with
      | some scope => simp [run, old, resume]
      | none =>
        cases work : pending.next with
        | finish answer => simp [run, old, work, resume]
        | @use Γ claim owner witness next =>
            let scope : Scope F.Context := ⟨owner, Γ⟩
            have step (n : Nat) : run world (n + 1) pending =
                if scope.live world then
                  run world n ⟨scope :: pending.retained, next witness⟩
                else .expired scope := by
              rw [run, old, work]
            rw [Nat.succ_add, step, step]
            split
            · exact ih _
            · rfl

theorem stale_pause_refused [DecidableEq F.Context] (world : OpenScopes F.Context)
    (fuel : Nat) {pending : Pending F Answer} {scope : Scope F.Context}
    (stale : firstExpired world pending = some scope) :
    resume world fuel (.paused pending) = .expired scope := by
  change run world fuel pending = .expired scope
  rw [run, stale]

theorem firstExpired_sound [DecidableEq F.Context] {world : OpenScopes F.Context}
    {pending : Pending F Answer} {scope : Scope F.Context} (stale : firstExpired world pending = some scope) :
    scope ∈ pending.retained ∧ scope.live world = false :=
  ⟨List.mem_of_find?_eq_some stale, by simpa using List.find?_some stale⟩

theorem run_completed [DecidableEq F.Context] (world : OpenScopes F.Context)
    (plan : Agenda F Answer) (retained : List (Scope F.Context)) (fuel : Nat)
    (enough : plan.openings.length ≤ fuel)
    (live : ∀ scope ∈ retained ++ plan.openings, scope.live world = true) :
    run world fuel ⟨retained, plan⟩ = .finished plan.conclusion := by
  have valid (kept : List (Scope F.Context)) (next : Agenda F Answer)
      (liveKept : ∀ scope ∈ kept, scope.live world = true) :
      firstExpired world ⟨kept, next⟩ = none := by
    apply List.find?_eq_none.mpr
    intro scope found
    simp [liveKept scope found]
  induction plan generalizing retained fuel with
  | finish answer =>
    have ok := valid retained (.finish answer) (fun scope mem => live scope (List.mem_append_left _ mem))
    rw [run, ok]
    rfl
  | @use Γ claim owner witness next ih =>
    cases fuel with
    | zero => simp [Agenda.openings] at enough
    | succ remaining =>
      let scope : Scope F.Context := ⟨owner, Γ⟩
      have ok := valid retained (.use owner witness next) (fun scope mem => live scope (List.mem_append_left _ mem))
      have each : ∀ scope_ ∈ retained ++ scope :: (next witness).openings,
          scope_.live world = true := live
      have opened : scope.live world = true := each scope (List.mem_append_right _ List.mem_cons_self)
      rw [run, ok]
      change (if scope.live world then
          run world remaining ⟨scope :: retained, next witness⟩ else .expired scope) =
        .finished (next witness).conclusion
      rw [ite_eq_left opened]
      apply ih witness
      · exact Nat.le_of_succ_le_succ enough
      · intro used mem
        apply each used
        simpa only [List.cons_append, List.mem_cons, List.mem_append, or_left_comm] using mem

/-- A prefix that paused cannot choose a different witness on a new set of
openings. It either reaches the identical pause or encounters a stale
scope from that prefix. No condition is imposed on the still-unrun suffix. -/
theorem reconcile_pause [DecidableEq F.Context] (old live : OpenScopes F.Context)
    {fuel : Nat} {initial saved : Pending F Answer} (paused : run old fuel initial = .paused saved) :
    initial.retained ⊆ saved.retained ∧
      ((run live fuel initial = .paused saved ∧ firstExpired live saved = none) ∨
        ∃ scope ∈ saved.retained, scope.live live = false ∧
          run live fuel initial = .expired scope) := by
  have opening (world : OpenScopes F.Context) (n : Nat) (q : Pending F Answer)
      {Γ : F.Context} {claim : F.Claim Γ} {owner : Owner}
      {witness : F.Witness claim} {next : F.Witness claim → Agenda F Answer}
      (check : firstExpired world q = none) (work : q.next = .use owner witness next) :
      run world (n + 1) q =
        if (Scope.mk owner Γ).live world then
          run world n ⟨⟨owner, Γ⟩ :: q.retained, next witness⟩
        else .expired ⟨owner, Γ⟩ := by
    rw [run, check, work]
  induction fuel generalizing initial with
  | zero =>
      cases oldCheck : firstExpired old initial with
      | some scope =>
        rw [run, oldCheck] at paused
        cases paused
      | none =>
        cases work : initial.next with
        | finish value =>
          rw [run, oldCheck, work] at paused
          cases paused
        | use owner witness next =>
          have eq : run old 0 initial = .paused initial := by rw [run, oldCheck, work]
          rw [eq] at paused
          obtain rfl := Progress.paused.inj paused
          refine ⟨fun _ h => h, ?_⟩
          cases newCheck : firstExpired live initial with
          | none => exact Or.inl ⟨by rw [run, newCheck, work], rfl⟩
          | some scope =>
            obtain ⟨mem, dead⟩ := firstExpired_sound newCheck
            exact Or.inr ⟨scope, mem, dead, by rw [run, newCheck]⟩
  | succ fuel ih =>
      cases oldCheck : firstExpired old initial with
      | some scope =>
        rw [run, oldCheck] at paused
        cases paused
      | none =>
        cases work : initial.next with
        | finish value =>
          rw [run, oldCheck, work] at paused
          cases paused
        | @use Γ claim owner witness next =>
          let scope : Scope F.Context := ⟨owner, Γ⟩
          have step := opening old fuel initial oldCheck work
          change run old (fuel + 1) initial =
            (if scope.live old then run old fuel ⟨scope :: initial.retained, next witness⟩
              else .expired scope) at step
          rw [step] at paused
          by_cases held : scope.live old
          · rw [ite_eq_left held] at paused
            obtain ⟨kept, redo⟩ := ih paused
            refine ⟨(fun _ mem => kept (List.mem_cons_of_mem _ mem)), ?_⟩
            cases check : firstExpired live initial with
            | some deadScope =>
              obtain ⟨mem, dead⟩ := firstExpired_sound check
              exact Or.inr ⟨deadScope, kept (List.mem_cons_of_mem _ mem), dead, by rw [run, check]⟩
            | none =>
              have again := opening live fuel initial check work
              change run live (fuel + 1) initial =
                (if scope.live live then run live fuel ⟨scope :: initial.retained, next witness⟩
                  else .expired scope) at again
              cases useNow : scope.live live with
              | false =>
                exact Or.inr ⟨scope, kept List.mem_cons_self, useNow, by rw [again, useNow]; rfl⟩
              | true =>
                rw [again, ite_eq_left useNow]
                exact redo
          · rw [ite_eq_right held] at paused
            cases paused

/-- A good continuation at a new live cut agrees with replaying the chosen
premise derivation from its start there. A stale prefix cannot yield completion
by switching from resumption to replay, or by supplying more fuel. -/
theorem resume_finished_iff_replay [DecidableEq F.Context] (old live : OpenScopes F.Context)
    {spent : Nat} (fuel : Nat) {initial saved : Pending F Answer} {value : Answer}
    (paused : run old spent initial = .paused saved) :
    resume live fuel (.paused saved) = .finished value ↔
      run live (spent + fuel) initial = .finished value := by
  rw [run_split]
  rcases (reconcile_pause old live paused).2 with ⟨same, _⟩ | ⟨scope, mem, dead, failure⟩
  · rw [same]
  · have stale : ∃ used, firstExpired live saved = some used := by
      apply Option.isSome_iff_exists.mp
      by_contra absent
      have none : firstExpired live saved = none := by
        cases h : firstExpired live saved <;> simp_all
      have valid := (List.find?_eq_none.mp none) scope mem
      simp [dead] at valid
    obtain ⟨used, oldest⟩ := stale
    rw [failure, stale_pause_refused live fuel oldest]
    simp [resume]

/-- A pause does not pin the entire world. It depends only on the
opening checks in its retained prefix and its supplied continuation.
Completion here does not authorize a later publication on another world. -/
theorem run_on_same_openings [DecidableEq F.Context] (a b : OpenScopes F.Context) (fuel : Nat)
    (pending : Pending F Answer)
    (agree : ∀ scope ∈ pending.retained ++ pending.next.openings, scope.live a = scope.live b) :
    run a fuel pending = run b fuel pending := by
  have seen (q : Pending F Answer)
      (h : ∀ scope ∈ q.retained ++ q.next.openings, scope.live a = scope.live b) :
      firstExpired a q = firstExpired b q :=
    List.find?_congr fun scope mem => congrArg (!·) (h scope (List.mem_append_left _ mem))
  induction fuel generalizing pending with
  | zero =>
      conv_lhs => rw [run, seen pending agree]
      conv_rhs => rw [run]
  | succ fuel ih =>
      conv_lhs => rw [run, seen pending agree]
      conv_rhs => rw [run]
      cases old : firstExpired b pending with
      | some _ => rfl
      | none =>
        cases work : pending.next with
        | finish _ => rfl
        | @use Γ claim owner witness next =>
          let scope : Scope F.Context := ⟨owner, Γ⟩
          have support : ∀ used ∈ pending.retained ++ scope :: (next witness).openings,
              used.live a = used.live b := by
            rw [work] at agree
            exact agree
          change (if scope.live a then run a fuel ⟨scope :: pending.retained, next witness⟩
            else .expired scope) = (if scope.live b then
              run b fuel ⟨scope :: pending.retained, next witness⟩ else .expired scope)
          rw [support scope (List.mem_append_right _ List.mem_cons_self)]
          split
          · apply ih
            intro used mem
            apply support used
            simpa only [List.cons_append, List.mem_cons, List.mem_append,
              or_left_comm] using mem
          · rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
