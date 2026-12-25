module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalLanguages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.BranchForms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SharedStacks

/-!
# Compiled clauses inside a general search, goal by goal

A search over lists of goals (`GoalLanguage`) can always go on. Compiled clauses are faster, but
only for some goals, and only while what they were compiled for is true. This module runs the two
together, in one search, and changes between them at every goal, in either direction, while any
number of branches wait and any number of scopes are open. Nothing is converted when it changes.

## The idea

*A compiled clause is its text and a frame.* Its goals stay as the clause has them, and refer to the
frame, which holds the values of the variables. Whoever wants to know what such a goal is reads it
there (`CompiledClauses.known`). So a goal of a clause **is** a goal of the search, or a block of
them, held by reference, and the list of goals of a branch may have both kinds side by side.

What is compiled is said by four functions (`CompiledClauses`):

* `look` reads a goal of a clause in a frame. How the frame keeps the values is its affair.
* `step` does a goal of a clause without reading it, for example the control in a clause body, or a
  test or a sum when the frame has numbers for it, or several of them at once. It may also say no.
* `pick` says which rules are to be tried for a goal, however the goal is held. It may say no: there
  are none for this goal, or they are not to be used now.
* `enter` enters a rule: a new frame, and the goals of its body, in a new store.

When `step` says no the goal is read, and when `pick` says no the search does this one goal itself.
What it leaves are goals of the search, and they are put before what is left of the clause. So "the
fast way cannot go on" is never an event of the whole machine: it is one goal done in another way.

## What has to be true

Two equations, for the goals to which the functions say yes (`CompiledClauses.Sound`): what `step`
does is what some steps of the search on this goal amount to, and the rules that are picked are,
entered one after the other, the branches that the search opens for the goal. They are about one
goal in one store. Nothing is asked about what comes after the goal, about other branches, or about
where scopes begin and end. Functions that say no more often are as good (`Sound.restrict`), and
functions that always say no need no proof (`Sound.resting`).

## What is proved

* `CompiledClauses.simulates`: the machine follows the search, whatever is compiled, if these two
  equations hold. If `most` rules are tried for a goal at most, `most + 2` of its steps make one of
  the search.
* `CompiledClauses.go_on_for_search`: with the frames of all branches in one arena, and with scopes
  as heights of the stack of branches, the machine shows what the search shows, in the same order,
  ends when it ends, and stops with the same error, on every query.
* `CompiledClauses.takes_over`: the machine can go on from any state in which the search can be, with
  everything that waits there.
* `CompiledClauses.decides`: whether the clauses are used may be decided anew before every step, on
  any ground: by a count, by a clock, by the state, or by something from outside.
* A clause gives its frame up when its last goal is taken up, before any rule is tried for it
  (`settle`), also when the search does the goal. Where the next frame then lies is the law of
  `SharedStacks`. No more than one frame goes at a time (`settle_le_one`, `CompiledClauses.tidy`).

## What is not covered

Frames are written once, when a rule is entered. The two machines have the same stores, so it is not
said here that a clause may leave out what nobody reads, or keep a value in another form.

## Related work

Compiled and interpreted tiers that change over between two tasks, for the bodies of equations
without commitments and with the order of answers left open, are in
`GSLT.LanguageDef.MixedTierExecution`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.SharedContinuation (Arena)
open Mettapedia.Machines.CreditSimulation (Machine Simulates GoesOnFor)

/-! ## Blocks of goals -/

/-- **A block of goals**: one or more, to be done one after the other. -/
structure Block (G : Type → Type) (S : Type) : Type where
  first : G S
  later : List (G S)

/-- The goals of a block. -/
def Block.goals {G : Type → Type} {S : Type} (b : Block G S) : List (G S) := b.first :: b.later

instance (G : Type → Type) [Scoped G] : Scoped (Block G) where
  rename f b := ⟨rename f b.first, b.later.map (rename f)⟩
  Mentions b s := Mentions b.first s ∨ ∃ a ∈ b.later, Mentions a s
  rename_id b := by rw [Scoped.rename_id, map_rename_id]
  rename_rename g f b := by rw [Scoped.rename_rename, map_rename_rename]
  mentions_rename := by
    rintro _ _ f b t (mentioned | ⟨a, member, mentioned⟩)
    · obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inl named, rfl⟩
    · obtain ⟨a', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr ⟨a', inside, named⟩, rfl⟩
  restrict b P inside := by
    obtain ⟨first, sameFirst⟩ := Scoped.restrict b.first P fun s named => inside s (.inl named)
    obtain ⟨later, sameLater⟩ := restrict_list b.later fun a member s named =>
      inside s (.inr ⟨a, member, named⟩)
    exact ⟨⟨first, later⟩, by rw [sameFirst, sameLater]⟩

section Readings

variable {P G G' : Type → Type} [Scoped P] [Scoped G] [Scoped G']

theorem Block.goals_rename {S T : Type} (f : S → T) (b : Block G S) :
    (rename f b).goals = b.goals.map (rename f) := rfl

/-- Read the goals of a branch. -/
def Reading.agenda (r : Reading G G') (σ : Type) : Reading (Agenda G σ) (Agenda G' σ) where
  read b := ⟨b.goals.map r.read, b.store⟩
  rename_read f b := by
    simp only [rename_agenda, List.map_map, Function.comp_def, r.rename_read]

/-- Read the goals of a branch, each as a block. -/
def Reading.blocks (r : Reading P (Block G)) (σ : Type) : Reading (Agenda P σ) (Agenda G σ) where
  read b := ⟨b.goals.flatMap fun a => (r.read a).goals, b.store⟩
  rename_read f b := by
    simp only [rename_agenda, List.map_flatMap, List.flatMap_map, ← Block.goals_rename,
      r.rename_read]

end Readings

/-! ## Frames -/

/-- **The frame of a clause**: the values of its variables, and the goals that its caller has left to
do after the call. The latter refer to the frame below. -/
structure GoalFrame (Env : Type) (P : Type → Type) (S : Type) : Type where
  env : Env
  back : List (P S)

/-- **What a branch does**: the goals of the clause whose frame is on top, or the rules for a call,
which it tries one after the other, before it does `back`. -/
inductive Activity (Call Rule σ : Type) (P : Type → Type) (S : Type) : Type where
  | run (store : σ) (goals : List (P S))
  | attempt (call : Call) (rules : List Rule) (store : σ) (cutTo : S) (back : List (P S))

section Frames

variable {Env Call Rule σ : Type} {P : Type → Type} {S T : Type}

instance (Env : Type) (P : Type → Type) [Scoped P] : Scoped (GoalFrame Env P) where
  rename f b := ⟨b.env, b.back.map (rename f)⟩
  Mentions b s := ∃ a ∈ b.back, Mentions a s
  rename_id b := by rw [map_rename_id]
  rename_rename g f b := by rw [map_rename_rename]
  mentions_rename := by
    rintro _ _ f b t ⟨a, member, mentioned⟩
    obtain ⟨a', inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
    exact ⟨s, ⟨a', inside, named⟩, rfl⟩
  restrict b P inside := by
    obtain ⟨back, same⟩ := restrict_list b.back fun a member s mentioned =>
      inside s ⟨a, member, mentioned⟩
    exact ⟨⟨b.env, back⟩, by rw [same]⟩

instance (Call Rule σ : Type) (P : Type → Type) [Scoped P] : Scoped (Activity Call Rule σ P) where
  rename f
    | .run τ K => .run τ (K.map (rename f))
    | .attempt call rules τ s back => .attempt call rules τ (f s) (back.map (rename f))
  Mentions b s :=
    match b with
    | .run _ K => ∃ a ∈ K, Mentions a s
    | .attempt _ _ _ s' back => s' = s ∨ ∃ a ∈ back, Mentions a s
  rename_id b := by cases b <;> simp only [map_rename_id, id_eq]
  rename_rename g f b := by cases b <;> simp only [map_rename_rename, Function.comp_apply]
  mentions_rename := by
    rintro _ _ f (⟨τ, K⟩ | ⟨call, rules, τ, s', back⟩) t mentioned
    · obtain ⟨a, member, mentioned⟩ := mentioned
      obtain ⟨a', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, ⟨a', inside, named⟩, rfl⟩
    · rcases mentioned with same | ⟨a, member, mentioned⟩
      · exact ⟨s', .inl rfl, same⟩
      · obtain ⟨a', inside, rfl⟩ := List.mem_map.mp member
        obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
        exact ⟨s, .inr ⟨a', inside, named⟩, rfl⟩
  restrict b P inside := by
    cases b with
    | run τ K =>
        obtain ⟨K', same⟩ := restrict_list K fun a member s named => inside s ⟨a, member, named⟩
        exact ⟨.run τ K', by simp only [same]⟩
    | attempt call rules τ s' back =>
        obtain ⟨back', same⟩ := restrict_list back fun a member s named =>
          inside s (.inr ⟨a, member, named⟩)
        exact ⟨.attempt call rules τ ⟨s', inside s' (.inl rfl)⟩ back', by simp only [same]⟩

/-- A branch of the machine: what it does, and the frames of the clauses it is in. -/
abbrev OnFrames (Env Call Rule σ : Type) (P : Type → Type) : Type → Type :=
  Framed (Activity Call Rule σ P) (GoalFrame Env P)

/-- The values of the clause on top. When there is no clause nothing refers to them. -/
def envOf [Inhabited Env] : List (GoalFrame Env P S) → Env
  | [] => default
  | frame :: _ => frame.env

theorem envOf_rename [Inhabited Env] [Scoped P] (f : S → T) (frames : List (GoalFrame Env P S)) :
    envOf (frames.map (rename f)) = envOf frames := by cases frames <;> rfl

/-- **A clause with nothing left to do gives its frame up.** With `K` left to do for the clause on
top: how many frames go, and what is left to do then, for the clause that is on top then. -/
def settle : List (P S) → List (GoalFrame Env P S) → ℕ × List (P S)
  | [], [] => (0, [])
  | [], frame :: below => ((settle frame.back below).1 + 1, (settle frame.back below).2)
  | a :: K, _ => (0, a :: K)

theorem settle_rename [Scoped P] (f : S → T) (K : List (P S)) (frames : List (GoalFrame Env P S)) :
    settle (K.map (rename f)) (frames.map (rename f)) =
      ((settle K frames).1, (settle K frames).2.map (rename f)) := by
  induction frames generalizing K with
  | nil => cases K <;> rfl
  | cons frame below ih =>
      cases K with
      | nil =>
          have there := ih frame.back
          change ((settle (frame.back.map (rename f)) (below.map (rename f))).1 + 1,
            (settle (frame.back.map (rename f)) (below.map (rename f))).2) = _
          rw [there]
          rfl
      | cons a K => rfl

/-- When nothing is left to do for any clause, all frames are gone. -/
theorem settle_done {K : List (P S)} {frames : List (GoalFrame Env P S)}
    (done : (settle K frames).2 = []) : frames.drop (settle K frames).1 = [] := by
  induction frames generalizing K with
  | nil => rw [List.drop_nil]
  | cons frame below ih =>
      cases K with
      | nil => exact ih done
      | cons a K => simp [settle] at done

/-- Every caller that waits has something left to do, but for the first. -/
def Tidy : List (GoalFrame Env P S) → Prop
  | [] => True
  | frame :: below => (frame.back = [] → below = []) ∧ Tidy below

theorem tidy_drop {frames : List (GoalFrame Env P S)} (tidy : Tidy frames) (n : ℕ) :
    Tidy (frames.drop n) := by
  induction n generalizing frames with
  | zero => exact tidy
  | succ n ih =>
      cases frames with
      | nil => exact tidy
      | cons frame below => exact ih tidy.2

theorem tidy_rename [Scoped P] (f : S → T) (frames : List (GoalFrame Env P S)) :
    Tidy (frames.map (rename f)) ↔ Tidy frames := by
  induction frames with
  | nil => exact Iff.rfl
  | cons frame below ih =>
      refine and_congr ?_ ih
      change (frame.back.map (rename f) = [] → below.map (rename f) = []) ↔ _
      rw [List.map_eq_nil_iff, List.map_eq_nil_iff]

/-- **One frame at most goes at a time** if callers wait only for calls after which something is left
to do. -/
theorem settle_le_one {K : List (P S)} {frames : List (GoalFrame Env P S)} (tidy : Tidy frames) :
    (settle K frames).1 ≤ 1 := by
  cases K with
  | cons a K => cases frames <;> exact Nat.zero_le 1
  | nil =>
      cases frames with
      | nil => exact Nat.zero_le 1
      | cons frame below =>
          cases shape : frame.back with
          | nil => simp [settle, shape, tidy.1 shape]
          | cons a K => simp [settle, shape]

/-- **The last goal of a clause is taken up without its frame.** -/
theorem settle_last {frame : GoalFrame Env P S} (below : List (GoalFrame Env P S))
    (left : frame.back ≠ []) : settle [] (frame :: below) = (1, frame.back) := by
  cases shape : frame.back with
  | nil => exact absurd shape left
  | cons a K => simp [settle, shape]

end Frames

/-! ## What is compiled -/

/-- **Compiled clauses** for a search over goals `G`. `R` are the goals of clauses as the clauses
have them, `Env` is what a frame holds, a `Call` is what is known of a goal when rules are tried for
it. The functions are explained at the head of the module. `step` and `pick` may look at what has
been shown so far, and so at the program as it is now. The rules for a call are those of the moment
when they are picked. -/
structure CompiledClauses (R G : Type → Type) [Scoped R] [Scoped G]
    (Env Call Rule σ ω ε : Type) where
  look : Env → Reading R (Block G)
  step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S)
  pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule)
  enter : Call → σ → Rule → Option (Env × Agenda (EitherForm R G) σ Unit)

namespace CompiledClauses

variable {R G : Type → Type} [Scoped R] [Scoped G] {Env Call Rule σ ω ε : Type}

section Machine

variable (C : CompiledClauses R G Env Call Rule σ ω ε) {S T : Type}

/-- **What a goal is**, held by reference or not, when these are the values of the clause. -/
def known (env : Env) : Reading (EitherForm R G) (Block G) where
  read
    | .inl r => (C.look env).read r
    | .inr a => ⟨a, []⟩
  rename_read f b :=
    match b with
    | .inl r => (C.look env).rename_read f r
    | .inr _ => rfl

/-- Goals of the search are what they are. -/
theorem known_goals (env : Env) (goals : List (G S)) :
    (goals.map (secondForm (B₁ := R)).read).flatMap (fun a => ((C.known env).read a).goals) =
      goals := by
  induction goals with
  | nil => rfl
  | cons a goals ih =>
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem known_search (env : Env) (b : Agenda G σ S) :
    ((C.known env).blocks σ).read (((secondForm (B₁ := R) (B₂ := G)).agenda σ).read b) = b :=
  congrArg (Agenda.mk · b.store) (C.known_goals env b.goals)

variable [Inhabited Env]

/-- **What is left to do in all**: for the clause on top, then for its caller, and so on, each read
in its frame. -/
def readAll : List (EitherForm R G S) → List (GoalFrame Env (EitherForm R G) S) → List (G S)
  | K, [] => K.flatMap fun a => ((C.known default).read a).goals
  | K, frame :: below =>
      (K.flatMap fun a => ((C.known frame.env).read a).goals) ++ readAll frame.back below

theorem readAll_append (K K' : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.readAll (K ++ K') frames =
      (K.flatMap fun a => ((C.known (envOf frames)).read a).goals) ++ C.readAll K' frames := by
  cases frames <;> simp only [readAll, envOf, List.flatMap_append, List.append_assoc]

theorem readAll_rename (f : S → T) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.readAll (K.map (rename f)) (frames.map (rename f)) = (C.readAll K frames).map (rename f) := by
  have one : ∀ (env : Env) (K : List (EitherForm R G S)),
      ((K.map (rename f)).flatMap fun a => ((C.known env).read a).goals) =
        (K.flatMap fun a => ((C.known env).read a).goals).map (rename f) := fun env K =>
    (congrArg Agenda.goals (((C.known env).blocks Unit).rename_read f ⟨K, ()⟩)).symm
  induction frames generalizing K with
  | nil => exact one default K
  | cons frame below ih =>
      change ((K.map (rename f)).flatMap fun a => ((C.known frame.env).read a).goals) ++
        C.readAll (frame.back.map (rename f)) (below.map (rename f)) = _
      rw [one, ih, readAll, List.map_append]

/-- What is left to do is the same without the frames that are given up. -/
theorem readAll_settle (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.readAll (settle K frames).2 (frames.drop (settle K frames).1) = C.readAll K frames := by
  induction frames generalizing K with
  | nil => cases K <;> rfl
  | cons frame below ih =>
      cases K with
      | nil => exact ih frame.back
      | cons a K => rfl

omit [Inhabited Env] in
/-- What is left of a block after its first goal, held as goals of the search, and then `K`. -/
def afterFirst (env : Env) (a : EitherForm R G S) (K : List (EitherForm R G S)) :
    List (EitherForm R G S) := ((C.known env).read a).later.map secondForm.read ++ K

theorem readAll_cons (a : EitherForm R G S) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.readAll (a :: K) frames = ((C.known (envOf frames)).read a).first ::
      C.readAll (C.afterFirst (envOf frames) a K) frames := by
  rw [afterFirst, readAll_append, known_goals]
  exact (C.readAll_append [a] K frames).trans (by rw [List.flatMap_singleton]; rfl)

omit [Inhabited Env] in
theorem afterFirst_rename (f : S → T) (env : Env) (a : EitherForm R G S)
    (K : List (EitherForm R G S)) :
    C.afterFirst env (rename f a) (K.map (rename f)) = (C.afterFirst env a K).map (rename f) := by
  simp only [afterFirst, ← (C.known env).rename_read, List.map_append]
  refine congrArg (· ++ _) ?_
  change (((C.known env).read a).later.map (rename f)).map secondForm.read = _
  rw [List.map_map, List.map_map]
  rfl

variable (L : GoalLanguage G σ ω ε)

omit [Inhabited Env] in
/-- The first of the goals of one clause that catches the error, and what goes on then. -/
def unwindOne (e : ε) (env : Env) :
    List (EitherForm R G S) → Option (S × Agenda (EitherForm R G) σ S)
  | [] => none
  | a :: K =>
      match L.unwind e ((C.known env).read a).goals with
      | some (s, b) => some (s, ((secondForm.agenda σ).read b).andThen K)
      | none => unwindOne e env K

/-- **Looking for a goal that catches the error**, in the clause on top, then in its caller, and so
on: how many frames go, the scope, and what goes on then. -/
def unwind (e : ε) : List (EitherForm R G S) → List (GoalFrame Env (EitherForm R G) S) →
    Option (ℕ × S × Agenda (EitherForm R G) σ S)
  | K, [] => (C.unwindOne L e default K).map fun r => (0, r)
  | K, frame :: below =>
      match C.unwindOne L e frame.env K with
      | some r => some (0, r)
      | none => (unwind e frame.back below).map fun r => (r.1 + 1, r.2)

omit [Inhabited Env] in
/-- A branch goes on with its goals, and then with `K`. -/
def goWith (K : List (EitherForm R G S)) (b : Agenda (EitherForm R G) σ S) :
    OnFrames Env Call Rule σ (EitherForm R G) S := ⟨.run b.store (b.goals ++ K), []⟩

/-- **What becomes of the move of a goal** when `K` is left to do after it and `taken` frames have
been given up. -/
def goOn (move : Move (Agenda (EitherForm R G) σ) ω ε S) (K : List (EitherForm R G S)) (taken : ℕ)
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ℕ × Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S :=
  match move with
  | .answer o => (taken, .answer o)
  | .next b => (taken, .next (goWith K b))
  | .split xs => (taken, .split (xs.map (Sum.map id (goWith (K.map (rename some))))))
  | .fork b b' => (taken, .fork (goWith (K.map (rename Inside.outer)) b) (goWith K b'))
  | .commit s b => (taken, .commit s (goWith K b))
  | .raise e =>
      match C.unwind L e K (frames.drop taken) with
      | some (n, s, b) => (taken + n, .commit s (goWith [] b))
      | none => (taken, .raise e)

/-- **A goal for which rules may be tried.** If rules are picked for it, they will be tried, and if
not, the search does it. If nothing is left to do for the clause after the goal, its frame goes
first. -/
def perform (found : List ω) (τ : σ) (a : EitherForm R G S) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ℕ × Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S :=
  match C.pick found S (envOf frames) a τ with
  | some (call, rules) =>
      ((settle (C.afterFirst (envOf frames) a K) frames).1,
        .split [.inr ⟨.attempt call rules τ none
          ((settle (C.afterFirst (envOf frames) a K) frames).2.map (rename some)), []⟩])
  | none =>
      C.goOn L
        ((L.act found S ((C.known (envOf frames)).read a).first τ).map (secondForm.agenda σ) id)
        (settle (C.afterFirst (envOf frames) a K) frames).2
        (settle (C.afterFirst (envOf frames) a K) frames).1 frames

/-- **The first goal of a branch.** If it is held by reference it may be done as it is. -/
def first (found : List ω) (τ : σ) (a : EitherForm R G S) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ℕ × Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S :=
  match a with
  | .inl r =>
      match C.step found S (envOf frames) r τ with
      | some move => C.goOn L move K 0 frames
      | none => C.perform L found τ (.inl r) K frames
  | .inr a => C.perform L found τ (.inr a) K frames

/-- The goals of a branch, one after the other. When none is left for any clause, the branch has an
answer. -/
def run (found : List ω) (τ : σ) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ℕ × Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S :=
  match (settle K frames).2 with
  | [] => ((settle K frames).1, .split [.inl (L.answer τ)])
  | a :: K' =>
      ((settle K frames).1 + (C.first L found τ a K' (frames.drop (settle K frames).1)).1,
        (C.first L found τ a K' (frames.drop (settle K frames).1)).2)

omit [Inhabited Env] in
/-- **Trying rules one after the other.** A rule that is entered puts its frame on the stack. While
rules are left a branch waits that will try them, and the last one leaves none. -/
def tryRules (call : Call) (τ : σ) (s : S) (back : List (EitherForm R G S)) :
    List Rule → Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S
  | [] => .split []
  | rule :: rules =>
      match C.enter call τ rule with
      | none => .next ⟨.attempt call rules τ s back, []⟩
      | some (env, b) =>
          match rules with
          | [] => .next ⟨.run b.store (b.goals.map (rename fun _ => s)), [⟨env, back⟩]⟩
          | next :: rules => .split
              [.inr ⟨.run b.store (b.goals.map (rename fun _ => some s)),
                [⟨env, back.map (rename some)⟩]⟩,
                .inr ⟨.attempt call (next :: rules) τ (some s) (back.map (rename some)), []⟩]

/-- **The rules of the machine.** -/
def rules (found : List ω) : StackRules (Activity Call Rule σ (EitherForm R G))
    (GoalFrame Env (EitherForm R G)) ω ε := fun _ doing frames =>
  match doing with
  | .run τ K => C.run L found τ K frames
  | .attempt call rules τ s back => (0, C.tryRules call τ s back rules)

end Machine

/-! ## What has to be true of the compiled clauses -/

/-- **What the compiled clauses have to get right**, for every goal to which `step` or `pick` says
yes: a step does what some steps of the search on this goal amount to, and the rules that are picked
leave, each entered by itself, the branches that the search opens for the goal, in this order. -/
structure Sound (C : CompiledClauses R G Env Call Rule σ ω ε) (L : GoalLanguage G σ ω ε) : Prop where
  step : ∀ (found : List ω) (env : Env) (r : R Cover) (τ : σ)
    (move : Move (Agenda (EitherForm R G) σ) ω ε Cover), C.step found Cover env r τ = some move →
      ∀ K : List (G Cover), AmountsTo L.rules found ⟨((C.look env).read r).goals ++ K, τ⟩
        (L.andThen K (move.map ((C.known env).blocks σ) id))
  pick : ∀ (found : List ω) (S : Type) (env : Env) (a : EitherForm R G S) (τ : σ) (call : Call)
    (rules : List Rule), C.pick found S env a τ = some (call, rules) →
      L.act found S ((C.known env).read a).first τ =
        .split ((rules.filterMap (C.enter call τ)).map fun x =>
          .inr (rename (fun _ => none) (((C.known x.1).blocks σ).read x.2)))

/-- The names of scopes play no part in what is said yes to. -/
structure Natural (C : CompiledClauses R G Env Call Rule σ ω ε) : Prop where
  step : ∀ (found : List ω) {S T : Type} (f : S → T) (env : Env) (r : R S) (τ : σ),
    C.step found T env (rename f r) τ = (C.step found S env r τ).map (Move.rename f)
  pick : ∀ (found : List ω) {S T : Type} (f : S → T) (env : Env) (a : EitherForm R G S) (τ : σ),
    C.pick found T env (rename f a) τ = C.pick found S env a τ

/-- The same clauses, with other answers to when they are used. -/
abbrev selecting (C : CompiledClauses R G Env Call Rule σ ω ε)
    (step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S))
    (pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule)) :
    CompiledClauses R G Env Call Rule σ ω ε := { C with step, pick }

/-- **A test may always say no.** Clauses that are used less often are as good. -/
theorem Sound.restrict {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε}
    (sound : C.Sound L)
    {step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S)}
    {pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule)}
    (fewerSteps : ∀ found S env r τ move, step found S env r τ = some move →
      C.step found S env r τ = some move)
    (fewerPicks : ∀ found S env a τ picked, pick found S env a τ = some picked →
      C.pick found S env a τ = some picked) : (C.selecting step pick).Sound L where
  step found env r τ move yes := sound.step found env r τ move (fewerSteps _ _ _ _ _ _ yes)
  pick found S env a τ call rules yes :=
    sound.pick found S env a τ call rules (fewerPicks _ _ _ _ _ _ yes)

/-- The clauses are never used: the search does every goal. -/
abbrev resting (C : CompiledClauses R G Env Call Rule σ ω ε) :
    CompiledClauses R G Env Call Rule σ ω ε :=
  C.selecting (fun _ _ _ _ _ => none) fun _ _ _ _ _ => none

theorem Sound.resting (C : CompiledClauses R G Env Call Rule σ ω ε) (L : GoalLanguage G σ ω ε) :
    C.resting.Sound L where
  step := by
    intro found env r τ move yes
    cases yes
  pick := by
    intro found S env a τ call rules yes
    cases yes

section Follow

variable {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε} {S T : Type}

/-- A step on one goal that does what the search does in one step. -/
theorem amountsTo_act (natural : L.Natural) {found : List ω} {b : Block G Cover} {τ : σ}
    {move : Move (Agenda G σ) ω ε Cover}
    (same : move = L.andThen b.later (L.act found Cover b.first τ)) (K : List (G Cover)) :
    AmountsTo L.rules found ⟨b.goals ++ K, τ⟩ (L.andThen K move) := by
  subst same
  rw [L.andThen_andThen]
  exact amountsTo_move (natural.rules found) ⟨b.goals ++ K, τ⟩

variable [Inhabited Env]

variable (C) in
/-- **What a branch of the machine stands for**: a branch that does goals for the branch with these
goals, read in their frames; a branch that tries rules for all the branches of the rules that will
be entered. -/
def branches (b : OnFrames Env Call Rule σ (EitherForm R G) S) : List (ω ⊕ Agenda G σ S) :=
  match b.state with
  | .run τ K => [.inr ⟨C.readAll K b.frames, τ⟩]
  | .attempt call rules τ s back => (rules.filterMap (C.enter call τ)).map fun x =>
      .inr ((rename (fun _ => s) (((C.known x.1).blocks σ).read x.2)).andThen
        (C.readAll back b.frames))

variable (C) in
/-- The relation of `branches`. It depends on what is compiled, not on when it is used. -/
def Stands (S : Type) (b : OnFrames Env Call Rule σ (EitherForm R G) S)
    (xs : List (ω ⊕ Agenda G σ S)) : Prop := xs = C.branches b

variable (C) in
/-- When the clauses are used plays no part in what is read. -/
theorem readAll_selecting
    (step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S))
    (pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule))
    (K : List (EitherForm R G S)) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    (C.selecting step pick).readAll K frames = C.readAll K frames := by
  induction frames generalizing K with
  | nil => rfl
  | cons frame below ih =>
      exact congrArg ((K.flatMap fun a => ((C.known frame.env).read a).goals) ++ ·) (ih frame.back)

variable (C) in
/-- When the clauses are used plays no part in what a branch stands for. -/
theorem stands_selecting
    (step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S))
    (pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule)) :
    (C.selecting step pick).Stands = C.Stands := by
  funext S b xs
  rcases b with ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩
  · exact congrArg (fun goals : List (G S) => xs = [Sum.inr ⟨goals, τ⟩])
      (C.readAll_selecting step pick K frames)
  · exact congrArg (fun goals : List (G S) => xs = (rules.filterMap (C.enter call τ)).map fun x =>
      .inr ((rename (fun _ => s) (((C.known x.1).blocks σ).read x.2)).andThen goals))
        (C.readAll_selecting step pick back frames)

theorem Stands.renamed (f : S → T) {b : OnFrames Env Call Rule σ (EitherForm R G) S}
    {xs : List (ω ⊕ Agenda G σ S)} (here : C.Stands S b xs) :
    C.Stands T (rename f b) (xs.map (renameItem f)) := by
  subst here
  rcases b with ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩
  · change [_] = [_]
    simp only [rename_framed, readAll_rename, renameItem_inr, rename_agenda]
  · change List.map _ (List.map _ _) = List.map _ _
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, renameItem_inr, Agenda.rename_andThen, Scoped.rename_rename,
      rename_framed, readAll_rename]
    rfl

omit [Inhabited Env] in
theorem unwindOne_reads (e : ε) (env : Env) (K : List (EitherForm R G S)) :
    L.unwind e (K.flatMap fun a => ((C.known env).read a).goals) =
      (C.unwindOne L e env K).map fun r => (r.1, ((C.known env).blocks σ).read r.2) := by
  induction K with
  | nil => rfl
  | cons a K ih =>
      simp only [List.flatMap_cons, GoalLanguage.unwind_append, unwindOne]
      cases L.unwind e ((C.known env).read a).goals with
      | none => exact ih
      | some r =>
          simp only [Option.elim_some, Option.map_some, Agenda.andThen, Reading.blocks,
            Reading.agenda, List.flatMap_append, known_goals]

/-- **Looking for a goal that catches the error finds the one that the search finds**, and leaves
what the search leaves. -/
theorem unwind_reads (e : ε) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    L.unwind e (C.readAll K frames) = (C.unwind L e K frames).map fun r =>
      (r.2.1, ⟨C.readAll r.2.2.goals (frames.drop r.1), r.2.2.store⟩) := by
  induction frames generalizing K with
  | nil =>
      simp only [readAll, unwind, unwindOne_reads, Option.map_map]
      rfl
  | cons frame below ih =>
      simp only [readAll, GoalLanguage.unwind_append, unwindOne_reads, unwind]
      cases C.unwindOne L e frame.env K with
      | some r => rfl
      | none =>
          simp only [Option.map_none, Option.elim_none, ih, Option.map_map]
          rfl

theorem goWith_stands (K : List (EitherForm R G S)) (b : Agenda (EitherForm R G) σ S)
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.Stands S ((goWith K b).onto frames)
      [.inr ((((C.known (envOf frames)).blocks σ).read b).andThen (C.readAll K frames))] := by
  change [_] = [Sum.inr (Agenda.mk (C.readAll (b.goals ++ K) frames) b.store)]
  rw [readAll_append]
  rfl

/-- The same for a branch that names new scopes, over frames under other names. -/
theorem goWith_stands_over (f : S → T) (K : List (EitherForm R G S))
    (b : Agenda (EitherForm R G) σ T) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.Stands T ((goWith (K.map (rename f)) b).onto (frames.map (rename f)))
      [.inr ((((C.known (envOf frames)).blocks σ).read b).andThen
        ((C.readAll K frames).map (rename f)))] := by
  have there := goWith_stands (C := C) (K.map (rename f)) b (frames.map (rename f))
  rwa [envOf_rename, readAll_rename] at there

/-- **A move of a goal, and what comes after it, are the same on the frames and in the search.** -/
theorem goOn_matches (move : Move (Agenda (EitherForm R G) σ) ω ε S)
    (K : List (EitherForm R G S)) (taken : ℕ)
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ((C.goOn L move K taken frames).2.onto
        (frames.drop (C.goOn L move K taken frames).1)).Matches C.Stands
      (L.andThen (C.readAll K (frames.drop taken))
        (move.map ((C.known (envOf (frames.drop taken))).blocks σ) id)) := by
  cases move with
  | answer o => exact .answer o
  | next b => exact .next (goWith_stands K b _)
  | commit s b => exact .commit (goWith_stands K b _)
  | fork b b' =>
      exact .fork (goWith_stands_over Inside.outer K b _) (goWith_stands K b' _)
  | split xs =>
      refine .split ?_
      simp only [List.map_map]
      induction xs with
      | nil => exact .nil
      | cons x xs ih =>
          cases x with
          | inl o => exact .answer ih
          | inr b => exact .branch (goWith_stands_over some K b _) ih
  | raise e =>
      have there := unwind_reads (C := C) (L := L) e K (frames.drop taken)
      simp only [goOn, Move.map, GoalLanguage.andThen]
      cases caught : C.unwind L e K (frames.drop taken) with
      | none =>
          rw [caught] at there
          simp only [there, Option.map_none]
          exact .raise e
      | some r =>
          rw [caught] at there
          simp only [there, Option.map_some]
          refine .commit ?_
          rw [← List.drop_drop]
          change [_] = [Sum.inr (Agenda.mk (C.readAll (r.2.2.goals ++ []) _) r.2.2.store)]
          rw [List.append_nil]
          rfl

omit [Inhabited Env] in
/-- A move of the search, held and read, is itself. -/
theorem map_known_search (env : Env) (move : Move (Agenda G σ) ω ε S) :
    (move.map ((secondForm (B₁ := R) (B₂ := G)).agenda σ) id).map ((C.known env).blocks σ) id =
      move := by
  have same : ∀ {S : Type} (b : Agenda G σ S),
      ((C.known env).blocks σ).read (((secondForm (B₁ := R) (B₂ := G)).agenda σ).read b) = b :=
    fun b => C.known_search env b
  cases move with
  | answer o => rfl
  | raise e => rfl
  | next b => exact congrArg Move.next (same b)
  | commit s b => exact congrArg (Move.commit s) (same b)
  | fork b b' => exact congrArg₂ Move.fork (same b) (same b')
  | split xs =>
      simp only [Move.map, List.map_map, Move.split.injEq]
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id xs)
      cases x with
      | inl o => rfl
      | inr b => exact congrArg Sum.inr (same b)

/-- **A goal is done as the search does it**, also when rules are tried for it. -/
theorem perform_matches (sound : C.Sound L) (found : List ω) (τ : σ) (a : EitherForm R G S)
    (K : List (EitherForm R G S)) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ((C.perform L found τ a K frames).2.onto
        (frames.drop (C.perform L found τ a K frames).1)).Matches C.Stands
      (L.rules found S ⟨C.readAll (a :: K) frames, τ⟩) := by
  rw [readAll_cons]
  simp only [GoalLanguage.rules, perform]
  cases picked : C.pick found S (envOf frames) a τ with
  | none =>
      have there := goOn_matches (C := C) (L := L)
        ((L.act found S ((C.known (envOf frames)).read a).first τ).map (secondForm.agenda σ) id)
        (settle (C.afterFirst (envOf frames) a K) frames).2
        (settle (C.afterFirst (envOf frames) a K) frames).1 frames
      rwa [map_known_search, readAll_settle] at there
  | some r =>
      obtain ⟨call, rules⟩ := r
      rw [sound.pick found S (envOf frames) a τ call rules picked]
      refine .split (.one ?_)
      change List.map _ (List.map _ _) = List.map _ _
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, Sum.map_inr, Framed.onto, List.nil_append, readAll_rename,
        readAll_settle]

/-- **The first goal of a branch does what some steps of the search on it amount to.** -/
theorem first_follows (natural : L.Natural) (sound : C.Sound L) (found : List ω) (τ : σ)
    (a : EitherForm R G Cover) (K : List (EitherForm R G Cover))
    (frames : List (GoalFrame Env (EitherForm R G) Cover)) :
    ((C.first L found τ a K frames).2.onto
        (frames.drop (C.first L found τ a K frames).1)).Follows C.Stands L.rules found
      [.inr ⟨C.readAll (a :: K) frames, τ⟩] 1 := by
  have search := perform_matches sound found τ a K frames
  rcases a with r | a
  · simp only [first]
    cases stepped : C.step found Cover (envOf frames) r τ with
    | none => exact .same (natural.rules found) search
    | some move =>
        have amounts := sound.step found (envOf frames) r τ move stepped (C.readAll K frames)
        have goals : ((C.look (envOf frames)).read r).goals ++ C.readAll K frames =
            C.readAll (.inl r :: K) frames :=
          ((C.readAll_append [.inl r] K frames).trans
            (congrArg (· ++ C.readAll K frames) (List.append_nil _))).symm
        rw [goals] at amounts
        exact .steps (goOn_matches move K 0 frames) amounts
  · exact .same (natural.rules found) search

theorem run_follows (natural : L.Natural) (sound : C.Sound L) (found : List ω) (τ : σ)
    (K : List (EitherForm R G Cover)) (frames : List (GoalFrame Env (EitherForm R G) Cover)) :
    ((C.run L found τ K frames).2.onto (frames.drop (C.run L found τ K frames).1)).Follows
      C.Stands L.rules found [.inr ⟨C.readAll K frames, τ⟩] 1 := by
  rw [← C.readAll_settle K frames]
  simp only [run]
  cases left : (settle K frames).2 with
  | nil =>
      rw [settle_done left]
      exact .same (natural.rules found) (.split (.answer .nil))
  | cons a K' =>
      rw [← List.drop_drop]
      exact first_follows natural sound found τ a K' _

/-- The steps that a branch may still make which only change how it is written: one for each rule
that is left to try, and one more. -/
def triesLeft (S : Type) (b : OnFrames Env Call Rule σ (EitherForm R G) S) : ℕ :=
  match b.state with
  | .run _ _ => 0
  | .attempt _ rules _ _ _ => rules.length + 1

omit [Inhabited Env] in
theorem credit_onto (move : Move (OnFrames Env Call Rule σ (EitherForm R G)) ω ε S)
    (rest : List (GoalFrame Env (EitherForm R G) S)) :
    (move.onto rest).credit triesLeft = move.credit triesLeft := by
  cases move with
  | split xs =>
      simp only [Move.onto, Move.credit, credits, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      cases x <;> rfl
  | _ => rfl

theorem goOn_credit (move : Move (Agenda (EitherForm R G) σ) ω ε S) (K : List (EitherForm R G S))
    (taken : ℕ) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    (C.goOn L move K taken frames).2.credit triesLeft = 0 := by
  cases move with
  | raise e =>
      simp only [goOn]
      cases C.unwind L e K (frames.drop taken) <;> rfl
  | split xs =>
      simp only [goOn, Move.credit, credits, List.map_map]
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          cases x <;> rfl
  | _ => rfl

variable {most : ℕ}

theorem perform_credit
    (bounded : ∀ (found : List ω) (env : Env) (a : EitherForm R G S) (τ : σ) (call : Call)
      (rules : List Rule), C.pick found S env a τ = some (call, rules) → rules.length ≤ most)
    (found : List ω) (τ : σ) (a : EitherForm R G S) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    (C.perform L found τ a K frames).2.credit triesLeft ≤ most + 1 := by
  simp only [perform]
  cases picked : C.pick found S (envOf frames) a τ with
  | none =>
      simp only [goOn_credit]
      exact Nat.zero_le _
  | some r => exact Nat.succ_le_succ (bounded found _ a τ r.1 r.2 picked)

theorem run_credit
    (bounded : ∀ (found : List ω) (env : Env) (a : EitherForm R G S) (τ : σ) (call : Call)
      (rules : List Rule), C.pick found S env a τ = some (call, rules) → rules.length ≤ most)
    (found : List ω) (τ : σ) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    (C.run L found τ K frames).2.credit triesLeft ≤ most + 1 := by
  simp only [run]
  cases (settle K frames).2 with
  | nil => exact Nat.zero_le _
  | cons a K' =>
      rcases a with r | a
      · simp only [first]
        cases C.step found S (envOf (frames.drop (settle K frames).1)) r τ with
        | none => exact perform_credit bounded found τ _ K' _
        | some move =>
            simp only [goOn_credit]
            exact Nat.zero_le _
      · exact perform_credit bounded found τ _ K' _

/-- A rule that is entered stands for the branch that the search opens for it. -/
theorem entered_stands (env : Env) (b : Agenda (EitherForm R G) σ Unit) (s : S)
    (back : List (EitherForm R G S)) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.Stands S ⟨.run b.store (b.goals.map (rename fun _ => s)), ⟨env, back⟩ :: frames⟩
      [.inr ((rename (fun _ => s) (((C.known env).blocks σ).read b)).andThen
        (C.readAll back frames))] := by
  rw [((C.known env).blocks σ).rename_read]
  rfl

/-- **Compiled clauses and the search, goal by goal, are the search.** Whatever is compiled, and
whenever it is used: if it does for one goal what the search does (`Sound`), the machine follows the
search, with every branch that waits and every scope that is open. It tries the rules for a goal one
after the other, where the search opens all that are entered at once, and so it makes up to
`most + 2` steps for one. -/
theorem simulates (natural : L.Natural) (sound : C.Sound L)
    (bounded : ∀ (found : List ω) (env : Env) (a : EitherForm R G Cover) (τ : σ) (call : Call)
      (rules : List Rule), C.pick found Cover env a τ = some (call, rules) → rules.length ≤ most) :
    BranchSimulation (fun found => (C.rules L found).own) L.rules C.Stands triesLeft (most + 2) where
  renamed f _ _ here := here.renamed f
  credit_renamed := by
    rintro _ _ f ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩ <;> rfl
  move := by
    rintro found ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩ _ rfl
    · refine ⟨1, run_follows natural sound found τ K frames, ?_⟩
      have cost := run_credit (L := L) bounded found τ K frames
      simp only [StackRules.own, credit_onto, CompiledClauses.rules]
      omega
    · refine ⟨0, ?_⟩
      simp only [StackRules.own, credit_onto, CompiledClauses.rules, List.drop_zero]
      cases rules with
      | nil => exact ⟨.unfold .nil, by simp [tryRules, Move.credit, credits, triesLeft]⟩
      | cons rule rules =>
          simp only [tryRules]
          cases entered : C.enter call τ rule with
          | none =>
              refine ⟨.rewrite ?_, by simp [Move.credit, triesLeft]⟩
              simp only [Stands, branches, List.filterMap_cons, entered, Framed.onto,
                List.nil_append]
          | some r =>
              obtain ⟨env, b⟩ := r
              cases rules with
              | nil =>
                  refine ⟨.rewrite ?_, by simp [Move.credit, triesLeft]⟩
                  simp only [branches, List.filterMap_cons, entered, List.filterMap_nil,
                    List.map_cons, List.map_nil]
                  exact entered_stands env b s back frames
              | cons next rules =>
                  refine ⟨.unfold ?_, by simp [Move.credit, credits, triesLeft]⟩
                  have there : (C.branches ⟨.attempt call (rule :: next :: rules) τ s back,
                      frames⟩).map (renameItem some) =
                      [.inr ((rename (fun _ => some s) (((C.known env).blocks σ).read b)).andThen
                        (C.readAll (back.map (rename some)) (frames.map (rename some))))] ++
                      C.branches ⟨.attempt call (next :: rules) τ (some s) (back.map (rename some)),
                        frames.map (rename some)⟩ := by
                    refine (Stands.renamed (C := C) some
                      (b := ⟨.attempt call (rule :: next :: rules) τ s back, frames⟩) rfl).trans ?_
                    change ((rule :: next :: rules).filterMap (C.enter call τ)).map _ = _
                    simp only [List.filterMap_cons, entered]
                    rfl
                  rw [there]
                  exact .branch (entered_stands env b (some s) (back.map (rename some))
                    (frames.map (rename some))) (.one rfl)

end Follow

/-! ## The names of scopes play no part -/

section Names

variable {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε} {S T : Type}

theorem unwindOne_rename (natural : L.Natural) (f : S → T) (e : ε) (env : Env)
    (K : List (EitherForm R G S)) :
    C.unwindOne L e env (K.map (rename f)) =
      (C.unwindOne L e env K).map (Prod.map f (rename f)) := by
  induction K with
  | nil => rfl
  | cons a K ih =>
      simp only [List.map_cons, unwindOne, ← (C.known env).rename_read, Block.goals_rename,
        natural.unwind]
      cases L.unwind e ((C.known env).read a).goals with
      | none => exact ih
      | some r =>
          simp only [Option.map_some, Prod.map, Agenda.rename_andThen, Reading.rename_read]

/-- What a branch goes on with, under other names. -/
theorem rename_goWith (f : S → T) (K : List (EitherForm R G S)) (b : Agenda (EitherForm R G) σ S)
    (rest : List (GoalFrame Env (EitherForm R G) S)) :
    rename f ((goWith K b : OnFrames Env Call Rule σ (EitherForm R G) S).onto rest) =
      (goWith (K.map (rename f)) (rename f b)).onto (rest.map (rename f)) :=
  congrArg (fun K' => (⟨.run b.store K', rest.map (rename f)⟩ :
    OnFrames Env Call Rule σ (EitherForm R G) T)) List.map_append

variable [Inhabited Env]

theorem unwind_rename (natural : L.Natural) (f : S → T) (e : ε) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.unwind L e (K.map (rename f)) (frames.map (rename f)) =
      (C.unwind L e K frames).map fun r => (r.1, f r.2.1, rename f r.2.2) := by
  induction frames generalizing K with
  | nil =>
      simp only [List.map_nil, unwind, unwindOne_rename natural, Option.map_map]
      rfl
  | cons frame below ih =>
      have there := ih frame.back
      change (match C.unwindOne L e frame.env (K.map (rename f)) with
        | some r => some (0, r)
        | none => (C.unwind L e (frame.back.map (rename f)) (below.map (rename f))).map
            fun r : ℕ × T × Agenda (EitherForm R G) σ T => (r.1 + 1, r.2)) = _
      rw [unwindOne_rename natural, there]
      simp only [unwind]
      cases C.unwindOne L e frame.env K with
      | some r => rfl
      | none =>
          simp only [Option.map_none, Option.map_map]
          rfl

theorem goOn_rename (natural : L.Natural) (f : S → T)
    (move : Move (Agenda (EitherForm R G) σ) ω ε S) (K : List (EitherForm R G S)) (taken : ℕ)
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.goOn (Call := Call) (Rule := Rule) L (move.rename f) (K.map (rename f)) taken
        (frames.map (rename f)) =
      ((C.goOn L move K taken frames).1, (C.goOn L move K taken frames).2.rename f) := by
  have go : ∀ {S T : Type} (f : S → T) (K : List (EitherForm R G S))
      (b : Agenda (EitherForm R G) σ S),
      rename f (goWith K b : OnFrames Env Call Rule σ (EitherForm R G) S) =
        goWith (K.map (rename f)) (rename f b) := fun f K b => by
    have there := rename_goWith (Env := Env) (Call := Call) (Rule := Rule) f K b []
    simpa only [Framed.onto, List.append_nil, List.map_nil] using there
  cases move with
  | answer o => rfl
  | next b => simp only [goOn, Move.rename, go]
  | commit s b => simp only [goOn, Move.rename, go]
  | fork b b' => simp only [goOn, Move.rename, go, map_outer_rename]
  | split xs =>
      simp only [goOn, Move.rename, List.map_map, Prod.mk.injEq, Move.split.injEq, true_and]
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl o => rfl
      | inr b =>
          simp only [Function.comp_apply, renameItem_inr, Sum.map_inr, go]
          rw [← map_some_rename, List.map_map]
  | raise e =>
      simp only [goOn, Move.rename, ← List.map_drop, unwind_rename natural]
      cases C.unwind L e K (frames.drop taken) with
      | none => rfl
      | some r => simp only [Option.map_some, go, List.map_nil]

theorem perform_rename (natural : L.Natural) (names : C.Natural) (f : S → T) (found : List ω)
    (τ : σ) (a : EitherForm R G S) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.perform L found τ (rename f a) (K.map (rename f)) (frames.map (rename f)) =
      ((C.perform L found τ a K frames).1, (C.perform L found τ a K frames).2.rename f) := by
  simp only [perform, envOf_rename, names.pick, afterFirst_rename, settle_rename]
  cases C.pick found S (envOf frames) a τ with
  | some r =>
      simp only [map_some_rename]
      rfl
  | none =>
      have first : ((C.known (envOf frames)).read (rename f a)).first =
          rename f ((C.known (envOf frames)).read a).first :=
        congrArg Block.first ((C.known (envOf frames)).rename_read f a).symm
      simp only [first, natural.act, Move.map_rename, goOn_rename natural]

theorem run_rename (natural : L.Natural) (names : C.Natural) (f : S → T) (found : List ω) (τ : σ)
    (K : List (EitherForm R G S)) (frames : List (GoalFrame Env (EitherForm R G) S)) :
    C.run L found τ (K.map (rename f)) (frames.map (rename f)) =
      ((C.run L found τ K frames).1, (C.run L found τ K frames).2.rename f) := by
  simp only [run, settle_rename]
  cases (settle K frames).2 with
  | nil => rfl
  | cons a K' =>
      have there : ∀ frames' : List (GoalFrame Env (EitherForm R G) S),
          C.first L found τ (rename f a) (K'.map (rename f)) (frames'.map (rename f)) =
            ((C.first L found τ a K' frames').1, (C.first L found τ a K' frames').2.rename f) := by
        intro frames'
        have search := perform_rename natural names f found τ a K' frames'
        rcases a with r | a
        · change (match C.step found T (envOf (frames'.map (rename f))) (rename f r) τ with
            | some move => C.goOn L move (K'.map (rename f)) 0 (frames'.map (rename f))
            | none => C.perform L found τ (.inl (rename f r)) (K'.map (rename f))
                (frames'.map (rename f))) = _
          rw [envOf_rename, names.step]
          simp only [first]
          cases C.step found S (envOf frames') r τ with
          | none => exact search
          | some move => exact goOn_rename natural f move K' 0 frames'
        · exact search
      simp only [List.map_cons, ← List.map_drop, there]

omit [Inhabited Env] in
theorem tryRules_rename (f : S → T) (call : Call) (τ : σ) (s : S)
    (back : List (EitherForm R G S)) (rules : List Rule) :
    C.tryRules call τ (f s) (back.map (rename f)) rules =
      (C.tryRules call τ s back rules).rename f := by
  cases rules with
  | nil => rfl
  | cons rule rules =>
      simp only [tryRules]
      cases C.enter call τ rule with
      | none => rfl
      | some r =>
          obtain ⟨env, b⟩ := r
          have body : ∀ {S T : Type} (f : S → T) (s : S),
              b.goals.map (rename fun _ => f s) = (b.goals.map (rename fun _ => s)).map (rename f) :=
            fun f s => (map_rename_rename f (fun _ => s) b.goals).symm
          cases rules with
          | nil =>
              simp only [body f s]
              rfl
          | cons next rules =>
              have there := body (Option.map f) (some s)
              simp only [Option.map_some] at there
              simp only [map_some_rename, there]
              rfl

/-- **The machine uses the names of scopes only as names.** -/
theorem rules_natural (natural : L.Natural) (names : C.Natural) (found : List ω) :
    (C.rules L found).Natural := by
  rintro S T f (⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩) frames
  · exact run_rename natural names f found τ K frames
  · exact congrArg (Prod.mk 0) (tryRules_rename f call τ s back rules)

end Names

/-! ## Scopes stay nested -/

section Nesting

variable {S T : Type}

/-- What a goal may still commit to, however it is held. -/
def usesOf (written : ∀ S : Type, R S → List (Use S)) (uses : ∀ S : Type, G S → List (Use S))
    (S : Type) : EitherForm R G S → List (Use S)
  | .inl r => written S r
  | .inr a => uses S a

/-- **Compiled clauses keep scopes nested.** `uses` says of the goals of the search what they may
still commit to, and `written` says it of the goals of clauses. It does not depend on the values of
their variables. What a step leaves may commit to what comes after the goal as the goal might
have. -/
structure Nests (C : CompiledClauses R G Env Call Rule σ ω ε)
    (written : ∀ S : Type, R S → List (Use S)) (uses : ∀ S : Type, G S → List (Use S)) : Prop where
  look : ∀ (env : Env) {S : Type} (r : R S),
    ((C.look env).read r).goals.flatMap (uses S) = written S r
  mentions : ∀ {S : Type} {r : R S} {s : S}, Mentions r s →
    .cut s ∈ written S r ∨ .arrow s ∈ written S r
  step : ∀ (found : List ω) (env : Env) (τ : σ) {r : R Height}
    {move : Move (Agenda (EitherForm R G) σ) ω ε Height} {j : ℕ} {rest : List (Use Height)},
    C.step found Height env r τ = some move → Nested j (written Height r ++ rest) →
      move.Keeps (fun j b => Nested j (b.goals.flatMap (usesOf written uses Height) ++ rest)) j

variable (written : ∀ S : Type, R S → List (Use S)) (uses : ∀ S : Type, G S → List (Use S))

/-- What the callers that wait may still commit to, the last one first. -/
def framesUses (frames : List (GoalFrame Env (EitherForm R G) S)) : List (Use S) :=
  frames.flatMap fun frame => frame.back.flatMap (usesOf written uses S)

/-- What a branch may still commit to, in the order in which it comes to it. -/
def branchUses (b : OnFrames Env Call Rule σ (EitherForm R G) S) : List (Use S) :=
  match b.state with
  | .run _ K => K.flatMap (usesOf written uses S) ++ framesUses written uses b.frames
  | .attempt _ _ _ s back =>
      .cut s :: (back.flatMap (usesOf written uses S) ++ framesUses written uses b.frames)

variable {written uses} {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε}

theorem mentions_uses (languageNests : L.Nests uses) (nests : C.Nests written uses)
    {K : List (EitherForm R G S)} {s : S} (mentioned : ∃ a ∈ K, Mentions a s) :
    .cut s ∈ K.flatMap (usesOf written uses S) ∨ .arrow s ∈ K.flatMap (usesOf written uses S) := by
  obtain ⟨a, member, mentioned⟩ := mentioned
  have here : .cut s ∈ usesOf written uses S a ∨ .arrow s ∈ usesOf written uses S a := by
    rcases a with r | a
    · exact nests.mentions mentioned
    · exact languageNests.mentions mentioned
  exact here.imp (fun h => List.mem_flatMap.mpr ⟨a, member, h⟩)
    fun h => List.mem_flatMap.mpr ⟨a, member, h⟩

theorem mentions_branchUses (languageNests : L.Nests uses) (nests : C.Nests written uses)
    {b : OnFrames Env Call Rule σ (EitherForm R G) S} {s : S} (mentioned : Mentions b s) :
    .cut s ∈ branchUses written uses b ∨ .arrow s ∈ branchUses written uses b := by
  have waiting : (∃ frame ∈ b.frames, Mentions frame s) →
      .cut s ∈ framesUses written uses b.frames ∨ .arrow s ∈ framesUses written uses b.frames := by
    rintro ⟨frame, member, mentioned⟩
    exact (mentions_uses languageNests nests mentioned).imp
      (fun h => List.mem_flatMap.mpr ⟨frame, member, h⟩)
      fun h => List.mem_flatMap.mpr ⟨frame, member, h⟩
  rcases b with ⟨⟨τ, K⟩ | ⟨call, rules, τ, s', back⟩, frames⟩
  · simp only [branchUses, List.mem_append]
    rcases mentioned with mentioned | mentioned
    · exact (mentions_uses languageNests nests mentioned).imp .inl .inl
    · exact (waiting mentioned).imp .inr .inr
  · simp only [branchUses, List.mem_cons, List.mem_append]
    rcases mentioned with (rfl | mentioned) | mentioned
    · exact .inl (.inl rfl)
    · exact (mentions_uses languageNests nests mentioned).imp (fun h => .inr (.inl h))
        fun h => .inr (.inl h)
    · exact (waiting mentioned).imp (fun h => .inr (.inr h)) fun h => .inr (.inr h)

omit [Scoped R] [Scoped G] in
theorem settle_uses (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    (settle K frames).2.flatMap (usesOf written uses S) ++
        framesUses written uses (frames.drop (settle K frames).1) =
      K.flatMap (usesOf written uses S) ++ framesUses written uses frames := by
  induction frames generalizing K with
  | nil => cases K <;> rfl
  | cons frame below ih =>
      cases K with
      | nil => exact ih frame.back
      | cons a K => rfl

theorem search_uses (goals : List (G S)) :
    (goals.map (secondForm (B₁ := R)).read).flatMap (usesOf written uses S) =
      goals.flatMap (uses S) := by
  rw [List.flatMap_map]
  rfl

theorem Nests.known (nests : C.Nests written uses) (env : Env) (a : EitherForm R G S) :
    ((C.known env).read a).goals.flatMap (uses S) = usesOf written uses S a := by
  rcases a with r | a
  · exact nests.look env r
  · exact List.append_nil _

theorem Nests.afterFirst (nests : C.Nests written uses) (env : Env) (a : EitherForm R G S)
    (K : List (EitherForm R G S)) :
    uses S ((C.known env).read a).first ++ (C.afterFirst env a K).flatMap (usesOf written uses S) =
      usesOf written uses S a ++ K.flatMap (usesOf written uses S) := by
  rw [← nests.known env a, CompiledClauses.afterFirst, List.flatMap_append, search_uses,
    Block.goals, List.flatMap_cons, List.append_assoc]

/-- What goes on when an error is caught may commit to what the goals might have. -/
theorem unwindOne_nested (languageNests : L.Nests uses) (nests : C.Nests written uses) {e : ε}
    {env : Env} {j : ℕ} {K : List (EitherForm R G Height)} {s : Height}
    {b : Agenda (EitherForm R G) σ Height} {rest : List (Use Height)}
    (caught : C.unwindOne L e env K = some (s, b))
    (nested : Nested j (K.flatMap (usesOf written uses Height) ++ rest)) :
    Nested (heights.kept j s) (b.goals.flatMap (usesOf written uses Height) ++ rest) := by
  induction K with
  | nil => simp [unwindOne] at caught
  | cons a K ih =>
      simp only [unwindOne] at caught
      rw [List.flatMap_cons, List.append_assoc] at nested
      cases here : L.unwind e ((C.known env).read a).goals with
      | none =>
          rw [here] at caught
          exact ih caught nested.later
      | some r =>
          obtain ⟨s', b'⟩ := r
          rw [here] at caught
          simp only [Option.some.injEq, Prod.mk.injEq] at caught
          obtain ⟨rfl, rfl⟩ := caught
          rw [← nests.known env a] at nested
          have after := languageNests.unwind here nested
          change Nested _ ((b'.goals.map secondForm.read ++ K).flatMap _ ++ rest)
          rwa [List.flatMap_append, search_uses, List.append_assoc]

variable [Inhabited Env]

theorem unwind_nested (languageNests : L.Nests uses) (nests : C.Nests written uses) {e : ε} {j n : ℕ}
    {K : List (EitherForm R G Height)} {frames : List (GoalFrame Env (EitherForm R G) Height)}
    {s : Height} {b : Agenda (EitherForm R G) σ Height}
    (caught : C.unwind L e K frames = some (n, s, b))
    (nested : Nested j
      (K.flatMap (usesOf written uses Height) ++ framesUses written uses frames)) :
    Nested (heights.kept j s) (b.goals.flatMap (usesOf written uses Height) ++
      framesUses written uses (frames.drop n)) := by
  induction frames generalizing K n with
  | nil =>
      simp only [unwind, Option.map_eq_some_iff] at caught
      obtain ⟨⟨s', b'⟩, here, same⟩ := caught
      cases same
      exact unwindOne_nested languageNests nests here nested
  | cons frame below ih =>
      simp only [unwind] at caught
      cases here : C.unwindOne L e frame.env K with
      | some r =>
          rw [here] at caught
          cases caught
          exact unwindOne_nested languageNests nests here nested
      | none =>
          rw [here] at caught
          simp only [Option.map_eq_some_iff] at caught
          obtain ⟨⟨n', s', b'⟩, inside, same⟩ := caught
          cases same
          exact ih inside nested.later

/-- **What a goal leaves, and what comes after it, stay nested.** -/
theorem goOn_keeps (languageNests : L.Nests uses) (nests : C.Nests written uses)
    {move : Move (Agenda (EitherForm R G) σ) ω ε Height} {K : List (EitherForm R G Height)}
    {taken : ℕ} {frames : List (GoalFrame Env (EitherForm R G) Height)} {j : ℕ}
    (later : Nested j (K.flatMap (usesOf written uses Height) ++
      framesUses written uses (frames.drop taken)))
    (keeps : move.Keeps (fun j b => Nested j (b.goals.flatMap (usesOf written uses Height) ++
      (K.flatMap (usesOf written uses Height) ++
        framesUses written uses (frames.drop taken)))) j) :
    ((C.goOn L move K taken frames).2.onto
        (frames.drop (C.goOn L move K taken frames).1)).Keeps
      (fun j b => Nested j (branchUses written uses b)) j := by
  have put : ∀ {j : ℕ} {b : Agenda (EitherForm R G) σ Height} {K : List (EitherForm R G Height)}
      {rest : List (GoalFrame Env (EitherForm R G) Height)},
      Nested j (b.goals.flatMap (usesOf written uses Height) ++
        (K.flatMap (usesOf written uses Height) ++ framesUses written uses rest)) →
        Nested j (branchUses written uses
          ((goWith K b : OnFrames Env Call Rule σ (EitherForm R G) Height).onto rest)) := by
    intro j b K rest nested
    change Nested j ((b.goals ++ K).flatMap _ ++ framesUses _ _ rest)
    rwa [List.flatMap_append, List.append_assoc]
  cases move with
  | answer o => trivial
  | next b => exact put keeps
  | commit s b => exact put keeps
  | fork b b' =>
      refine ⟨?_, put keeps.2⟩
      rw [rename_goWith, inFork_outer, inFork_outer]
      exact put keeps.1
  | split xs =>
      intro b member after
      obtain ⟨y, there, shape⟩ := List.mem_map.mp member
      obtain ⟨x, here, rfl⟩ := List.mem_map.mp there
      cases x with
      | inl o => cases shape
      | inr b₀ =>
          rw [← Sum.inr.inj shape]
          change Nested _ (branchUses _ _ (rename _ ((goWith _ b₀ :
            OnFrames Env Call Rule σ (EitherForm R G) (Option Height)).onto _)))
          rw [rename_goWith, inSplit_some, inSplit_some]
          exact put (keeps b₀ here after)
  | raise e =>
      simp only [goOn]
      cases caught : C.unwind L e K (frames.drop taken) with
      | none => trivial
      | some r =>
          obtain ⟨n, s, b⟩ := r
          have there := unwind_nested languageNests nests caught later
          rw [List.drop_drop] at there
          exact put (K := []) there

theorem perform_keeps (languageNests : L.Nests uses) (nests : C.Nests written uses)
    (found : List ω) (τ : σ) {a : EitherForm R G Height} {K : List (EitherForm R G Height)}
    {frames : List (GoalFrame Env (EitherForm R G) Height)} {j : ℕ}
    (nested : Nested j ((a :: K).flatMap (usesOf written uses Height) ++
      framesUses written uses frames)) :
    ((C.perform L found τ a K frames).2.onto
        (frames.drop (C.perform L found τ a K frames).1)).Keeps
      (fun j b => Nested j (branchUses written uses b)) j := by
  rw [List.flatMap_cons, ← nests.afterFirst (envOf frames), List.append_assoc,
    ← settle_uses] at nested
  simp only [perform]
  cases C.pick found Height (envOf frames) a τ with
  | some r =>
      intro b member after
      rw [Sum.inr.inj (List.mem_singleton.mp member)]
      change Nested (j + after) (.cut (.upFrom j) :: (List.flatMap _ (List.map _ (List.map _ _)) ++
        framesUses _ _ (List.map _ (List.map _ _))))
      rw [inSplit_some, inSplit_some]
      exact ⟨j, Nat.le_add_right .., rfl, nested.later⟩
  | none =>
      refine goOn_keeps languageNests nests nested.later ?_
      refine Move.Keeps.read (secondForm.agenda σ) ?_ (languageNests.act found τ nested)
      intro j b here
      change Nested j ((b.goals.map secondForm.read).flatMap _ ++ _)
      rwa [search_uses]

theorem run_keeps (languageNests : L.Nests uses) (nests : C.Nests written uses) (found : List ω)
    (τ : σ) {K : List (EitherForm R G Height)}
    {frames : List (GoalFrame Env (EitherForm R G) Height)} {j : ℕ}
    (nested : Nested j (K.flatMap (usesOf written uses Height) ++
      framesUses written uses frames)) :
    ((C.run L found τ K frames).2.onto (frames.drop (C.run L found τ K frames).1)).Keeps
      (fun j b => Nested j (branchUses written uses b)) j := by
  rw [← settle_uses] at nested
  simp only [run]
  cases left : (settle K frames).2 with
  | nil =>
      intro b member
      simp at member
  | cons a K' =>
      rw [left] at nested
      rw [← List.drop_drop]
      have search := perform_keeps languageNests nests found τ nested
      rw [List.flatMap_cons, List.append_assoc] at nested
      rcases a with r | a
      · simp only [first]
        cases stepped : C.step found Height (envOf (frames.drop (settle K frames).1)) r τ with
        | none => exact search
        | some move =>
            exact goOn_keeps languageNests nests nested.later (nests.step found _ τ stepped nested)
      · exact search

theorem usesOf_rename (languageNests : L.Nests uses) (nests : C.Nests written uses) (f : S → T)
    (a : EitherForm R G S) :
    usesOf written uses T (rename f a) = (usesOf written uses S a).map (Use.map f) := by
  rw [← nests.known default, ← nests.known default, ← (C.known default).rename_read,
    Block.goals_rename, List.flatMap_map, List.map_flatMap]
  exact congrArg (fun g => ((C.known default).read a).goals.flatMap g)
    (funext fun a => languageNests.renamed f a)

theorem goals_uses_rename (languageNests : L.Nests uses) (nests : C.Nests written uses) (f : S → T)
    (goals : List (EitherForm R G S)) :
    (goals.map (rename f)).flatMap (usesOf written uses T) =
      (goals.flatMap (usesOf written uses S)).map (Use.map f) := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun g => goals.flatMap g) (funext fun a => usesOf_rename languageNests nests f a)

theorem tryRules_keeps (languageNests : L.Nests uses) (nests : C.Nests written uses) (call : Call)
    (τ : σ) {s : Height} {back : List (EitherForm R G Height)} (rules : List Rule)
    {frames : List (GoalFrame Env (EitherForm R G) Height)} {j : ℕ}
    (nested : Nested j (.cut s :: (back.flatMap (usesOf written uses Height) ++
      framesUses written uses frames))) :
    ((C.tryRules call τ s back rules).onto frames).Keeps
      (fun j b => Nested j (branchUses written uses b)) j := by
  cases rules with
  | nil =>
      intro b member
      simp at member
  | cons rule rules =>
      simp only [tryRules]
      cases C.enter call τ rule with
      | none => exact nested
      | some r =>
          obtain ⟨env, b⟩ := r
          cases rules with
          | nil =>
              change Nested j ((b.goals.map (rename fun _ => s)).flatMap _ ++
                (back.flatMap _ ++ framesUses _ _ frames))
              rw [goals_uses_rename languageNests nests]
              exact nested.inside _
          | cons next rules =>
              have waits : ∀ after, Nested (j + after) (.cut s ::
                  (((back.map (rename some)).map (rename (heights.inSplit j))).flatMap
                      (usesOf written uses Height) ++
                    framesUses written uses
                      ((frames.map (rename some)).map (rename (heights.inSplit j))))) := by
                intro after
                rw [inSplit_some, inSplit_some]
                exact nested.mono (Nat.le_add_right ..)
              intro b' member after
              rcases List.mem_cons.mp member with same | member
              · rw [Sum.inr.inj same]
                change Nested (j + after) (((b.goals.map (rename fun _ => some s)).map
                    (rename (heights.inSplit j))).flatMap _ ++
                  (((back.map (rename some)).map (rename (heights.inSplit j))).flatMap _ ++
                    framesUses _ _ ((frames.map (rename some)).map (rename (heights.inSplit j)))))
                rw [map_rename_rename, goals_uses_rename languageNests nests]
                exact (waits after).inside _
              · rw [Sum.inr.inj (List.mem_singleton.mp member)]
                exact waits after

/-- **No commitment of the machine goes wrong**: the scopes of its branches are nested. -/
theorem rules_nesting (languageNests : L.Nests uses) (nests : C.Nests written uses)
    (found : List ω) :
    Search.Commitment.Nesting (C.rules L found).own
      fun j b => Nested j (branchUses written uses b) where
  below nested _ mentioned := nested.below (mentions_branchUses languageNests nests mentioned)
  move := by
    rintro j ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩ nested
    · exact run_keeps languageNests nests found τ nested
    · exact tryRules_keeps languageNests nests call τ rules nested

end Nesting

/-! ## No caller waits for a last call -/

section Callers

variable {P : Type → Type} {S T : Type}

/-- Callers wait only for calls after which something is left to do, but for the first. -/
def TidyBranch (b : OnFrames Env Call Rule σ P S) : Prop :=
  match b.state with
  | .run _ _ => Tidy b.frames
  | .attempt _ _ _ _ back => (back = [] → b.frames = []) ∧ Tidy b.frames

theorem tidyBranch_rename [Scoped P] (f : S → T) (b : OnFrames Env Call Rule σ P S) :
    TidyBranch (rename f b) ↔ TidyBranch b := by
  rcases b with ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩
  · exact tidy_rename f frames
  · refine and_congr ?_ (tidy_rename f frames)
    change (back.map (rename f) = [] → frames.map (rename f) = []) ↔ _
    rw [List.map_eq_nil_iff, List.map_eq_nil_iff]

variable {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε} [Inhabited Env]

theorem goOn_tidy {move : Move (Agenda (EitherForm R G) σ) ω ε S} {K : List (EitherForm R G S)}
    {taken : ℕ} {frames : List (GoalFrame Env (EitherForm R G) S)} (tidy : Tidy frames) :
    ((C.goOn L move K taken frames).2.onto (frames.drop (C.goOn L move K taken frames).1)).All
      (TidyBranch (Call := Call) (Rule := Rule)) := by
  cases move with
  | answer o => trivial
  | next b => exact tidy_drop tidy taken
  | commit s b => exact tidy_drop tidy taken
  | fork b b' => exact ⟨(tidy_rename _ _).mpr (tidy_drop tidy taken), tidy_drop tidy taken⟩
  | split xs =>
      intro b member
      obtain ⟨y, inside, shape⟩ := List.mem_map.mp member
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp inside
      cases x with
      | inl o => cases shape
      | inr b₀ =>
          rw [← Sum.inr.inj shape]
          exact (tidy_rename _ _).mpr (tidy_drop tidy taken)
  | raise e =>
      simp only [goOn]
      cases C.unwind L e K (frames.drop taken) with
      | none => trivial
      | some r => exact tidy_drop tidy _

theorem rules_tidy (found : List ω) {b : OnFrames Env Call Rule σ (EitherForm R G) S}
    (tidy : TidyBranch b) : ((C.rules L found).own S b).All TidyBranch := by
  have performed : ∀ (τ : σ) (a : EitherForm R G S) (K : List (EitherForm R G S))
      (frames : List (GoalFrame Env (EitherForm R G) S)), Tidy frames →
      ((C.perform L found τ a K frames).2.onto
        (frames.drop (C.perform L found τ a K frames).1)).All
          (TidyBranch (Call := Call) (Rule := Rule)) := by
    intro τ a K frames tidy
    simp only [perform]
    cases C.pick found S (envOf frames) a τ with
    | none => exact goOn_tidy tidy
    | some r =>
        intro b member
        rw [Sum.inr.inj (List.mem_singleton.mp member)]
        refine ⟨fun none => ?_, (tidy_rename _ _).mpr (tidy_drop tidy _)⟩
        change List.map _ _ = []
        rw [settle_done (List.map_eq_nil_iff.mp none), List.map_nil]
  rcases b with ⟨⟨τ, K⟩ | ⟨call, rules, τ, s, back⟩, frames⟩
  · change Move.All _ ((C.run L found τ K frames).2.onto
      (frames.drop (C.run L found τ K frames).1))
    simp only [run]
    cases (settle K frames).2 with
    | nil =>
        intro b member
        simp at member
    | cons a K' =>
        rw [← List.drop_drop]
        have rest := tidy_drop (show Tidy frames from tidy) (settle K frames).1
        rcases a with r | a
        · simp only [first]
          cases C.step found S (envOf (frames.drop (settle K frames).1)) r τ with
          | none => exact performed τ _ K' _ rest
          | some move => exact goOn_tidy rest
        · exact performed τ _ K' _ rest
  · change Move.All _ ((C.tryRules call τ s back rules).onto frames)
    obtain ⟨waits, tidy⟩ := tidy
    cases rules with
    | nil =>
        intro b member
        simp at member
    | cons rule rules =>
        simp only [tryRules]
        cases C.enter call τ rule with
        | none => exact ⟨waits, tidy⟩
        | some r =>
            cases rules with
            | nil => exact ⟨waits, tidy⟩
            | cons next rules =>
                have waits' : back.map (rename some) = [] → frames.map (rename some) = [] := by
                  rwa [List.map_eq_nil_iff, List.map_eq_nil_iff]
                intro b member
                rcases List.mem_cons.mp member with same | member
                · rw [Sum.inr.inj same]
                  exact ⟨waits', (tidy_rename _ _).mpr tidy⟩
                · rw [Sum.inr.inj (List.mem_singleton.mp member)]
                  exact ⟨waits', (tidy_rename _ _).mpr tidy⟩

/-- **The machine keeps it so that at most one frame goes at a time** (`settle_le_one`). -/
theorem tidy (m : Stack ω (OnFrames Env Call Rule σ (EitherForm R G) Height) ε)
    (before : ∀ b, some (.inr b) ∈ m.places → TidyBranch b) :
    ∀ b, some (.inr b) ∈ (stackStep (fun found => (C.rules L found).own) m).places →
      TidyBranch b :=
  all_stackStep (P := TidyBranch) tidyBranch_rename m (fun _ => rules_tidy m.found) before

end Callers

/-! ## Down to the search -/

section Whole

variable {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε}
  {written : ∀ S : Type, R S → List (Use S)} {uses : ∀ S : Type, G S → List (Use S)}
  [Inhabited Env] {most : ℕ}

/-- **All that has to be known** of a language of goals and of clauses that are compiled for it. -/
structure Admissible (C : CompiledClauses R G Env Call Rule σ ω ε) (L : GoalLanguage G σ ω ε)
    (written : ∀ S : Type, R S → List (Use S)) (uses : ∀ S : Type, G S → List (Use S))
    (most : ℕ) : Prop where
  language : L.Natural
  languageNests : L.Nests uses
  names : C.Natural
  nests : C.Nests written uses
  sound : C.Sound L
  bounded : ∀ (found : List ω) (env : Env) (a : EitherForm R G Cover) (τ : σ) (call : Call)
    (rules : List Rule), C.pick found Cover env a τ = some (call, rules) → rules.length ≤ most

variable (C written uses most) in
/-- The states of the machine and of the search that belong together. It depends on what is compiled,
and not on when it is used. -/
def Related : ℕ → SharedStack (Activity Call Rule σ (EitherForm R G))
    (GoalFrame Env (EitherForm R G)) ω ε → Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε → Prop :=
  ArenaStands C.Stands triesLeft (fun j b => Nested j (branchUses written uses b)) (most + 2)

/-- **The machine goes on for the search**, from all states that belong together. The frames of all
branches lie in one arena, which is cut back as far as `keep` says. -/
theorem goes_on (ok : C.Admissible L written uses most) {keep : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) :
    Simulates (sharedMachine keep (C.rules L)) (progressMachine addresses L.rules) (2 * (most + 2))
      (C.Related written uses most) :=
  arena_simulates enough (fun found => rules_natural ok.language ok.names found)
    (fun found => rules_nesting ok.languageNests ok.nests found)
    (fun found => ok.language.rules found) (simulates ok.language ok.sound ok.bounded)
    (Nat.succ_pos _)

/-- **Whether the clauses are used may be decided anew before every step, on any ground.** `step` and
`pick` are other answers to the question when they are used; for example the answer never, by
`Admissible.resting`. -/
theorem decides
    {step : List ω → ∀ S : Type, Env → R S → σ → Option (Move (Agenda (EitherForm R G) σ) ω ε S)}
    {pick : List ω → ∀ S : Type, Env → EitherForm R G S → σ → Option (Call × List Rule)}
    (ok : C.Admissible L written uses most)
    (ok' : (C.selecting step pick).Admissible L written uses most) {keep keep' : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (enough' : ∀ n l, n ≤ l → n ≤ keep' n l) {N : Type}
    (use : N → SharedStack (Activity Call Rule σ (EitherForm R G))
      (GoalFrame Env (EitherForm R G)) ω ε → Bool)
    (after : N → SharedStack (Activity Call Rule σ (EitherForm R G))
      (GoalFrame Env (EitherForm R G)) ω ε → N) :
    Simulates ((sharedMachine keep (C.rules L)).deciding
        (sharedMachine keep' ((C.selecting step pick).rules L)) use after)
      (progressMachine addresses L.rules) (2 * (most + 2))
      fun k z c => C.Related written uses most k z.2 c := by
  have others := goes_on ok' enough'
  rw [Related, stands_selecting] at others
  exact (goes_on ok enough).deciding others use after

omit [Inhabited Env] in
/-- The clauses may rest: then nothing has to be known of what they do. -/
theorem Admissible.resting (ok : C.Admissible L written uses most) :
    C.resting.Admissible L written uses most where
  language := ok.language
  languageNests := ok.languageNests
  names := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  nests := ⟨ok.nests.look, ok.nests.mentions, by
    intro found env τ r move j rest yes
    cases yes⟩
  sound := .resting C L
  bounded := by
    intro found env a τ call rules yes
    cases yes

/-- The machine and the search at the start of a query belong together. -/
theorem related_start (ok : C.Admissible L written uses most) (env : Env)
    (b : Agenda (EitherForm R G) σ Unit) :
    C.Related written uses most 0 (.start ⟨.run b.store b.goals, [⟨env, []⟩]⟩)
      (.start (((C.known env).blocks σ).read b)) := by
  refine arenaStands_start (fun f _ _ here => here.renamed f) ?_ ?_
  · change [_] = [Sum.inr (Agenda.mk (C.readAll b.goals [⟨env, []⟩]) b.store)]
    rw [readAll, show C.readAll ([] : List (EitherForm R G Unit)) [] = [] from rfl, List.append_nil]
    rfl
  · change Nested 0 ((b.goals.map (rename fun _ => Height.upFrom 0)).flatMap
      (usesOf written uses Height) ++ [])
    rw [goals_uses_rename ok.languageNests ok.nests]
    have top : Nested 0 [.cut (Height.upFrom 0)] := ⟨0, le_rfl, rfl, trivial⟩
    exact top.inside _

/-- **From the start of a query** `b`, whose goals may be held by reference to `env`: the machine
shows the same answers as the search, in the same order and number, also when the search does not
end, it ends when the search does, and with the same error; and it is at most `2 * (most + 2)` times
as long about it (`same_answers`, `GoesOnFor.ends_within`). -/
theorem go_on_for_search (ok : C.Admissible L written uses most) {keep : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (env : Env) (b : Agenda (EitherForm R G) σ Unit) :
    GoesOnFor (sharedMachine keep (C.rules L)) (progressMachine addresses L.rules) (2 * (most + 2))
      0 (.start ⟨.run b.store b.goals, [⟨env, []⟩]⟩) (.start (((C.known env).blocks σ).read b)) :=
  (goes_on ok enough).goesOnFor (related_start ok env b)

/-- A branch of the search, on a stack without frames. -/
def onStack : Reading (Agenda G σ) (Activity Call Rule σ (EitherForm R G)) where
  read b := .run b.store (b.goals.map secondForm.read)
  rename_read f b := by
    change Activity.run b.store ((b.goals.map secondForm.read).map (rename f)) =
      .run b.store ((b.goals.map (rename f)).map secondForm.read)
    rw [List.map_map, List.map_map]
    rfl

/-- The machine that takes over, and the search that it takes over from, belong together. -/
theorem related_takeOver (ok : C.Admissible L written uses most)
    {m : Stack ω (Agenda G σ Height) ε}
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height))) m.search.pending) :
    C.Related written uses most (dead m.places) (.takeOver onStack m) m.search.readdress := by
  have related := arenaStands_takeOver (stands := C.Stands) (credit := triesLeft)
    (nested := fun j b => Nested j (branchUses written uses b)) (s := most + 2)
    (onStack (R := R) (Call := Call) (Rule := Rule)) (fun b => by
      change [_] = [Sum.inr (Agenda.mk (C.readAll (b.goals.map secondForm.read) []) b.store)]
      rw [readAll, known_goals])
    (fun nested => (ok.languageNests.rules_nesting []).below nested)
    (fun {j b} nested => by
      change Nested j ((b.goals.map secondForm.read).flatMap _ ++ [])
      rwa [search_uses, List.append_nil]) stacked
  have nothing : ∀ xs : List (ω ⊕ Agenda G σ Cover), credits triesLeft (xs.map (Sum.map id fun b =>
      (⟨onStack.read b, []⟩ : OnFrames Env Call Rule σ (EitherForm R G) Cover))) = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, credits_cons, ih]
        cases x <;> rfl
  rwa [nothing] at related

/-- **The machine may take over from the search in the middle**, from any state in which a stack of
branches of the search can be. Every branch that waits stays where it is, with its goals as they
are, and every scope keeps its height. -/
theorem takes_over (ok : C.Admissible L written uses most) {keep : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) {m : Stack ω (Agenda G σ Height) ε}
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height))) m.search.pending) :
    GoesOnFor (sharedMachine keep (C.rules L)) (progressMachine addresses L.rules) (2 * (most + 2))
      (dead m.places) (.takeOver onStack m) m.search.readdress :=
  (goes_on ok enough).goesOnFor (related_takeOver ok stacked)

end Whole

/-! ## Axioms -/

#print axioms settle_le_one
#print axioms unwind_reads
#print axioms goOn_matches
#print axioms perform_matches
#print axioms simulates
#print axioms rules_natural
#print axioms rules_nesting
#print axioms tidy
#print axioms decides
#print axioms go_on_for_search
#print axioms takes_over

end CompiledClauses

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
