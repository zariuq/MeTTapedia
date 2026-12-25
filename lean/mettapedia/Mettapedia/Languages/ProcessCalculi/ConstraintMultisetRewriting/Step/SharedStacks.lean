module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.BranchSimulation
public import Mettapedia.Machines.SharedFrames

/-!
# Branches whose stacks of frames lie in one arena

A branch of a search usually has a stack of its own: the goals still to be proved, or the frames of
the clauses it is in. When a branch splits, the new branches have most of their frames in common. A
machine keeps the frames of all branches in one arena, and a waiting branch holds only the address
of its newest frame, its root. When may a frame be given back, or its place be used again?

## The law

*A frame may be overwritten when no waiting branch has a root as high as its address, and the branch
that runs has taken it off its stack.* So before new frames are put on, the arena is cut back to the
highest root that is still wanted: `max (reach below) c`, where `below` are the waiting branches and
`c` is what is left of the stack of the branch that runs. Nothing else has to be known.

There is no case of its own for a last call. A rule says how many frames it takes off the stack and
which frames it puts on (`StackRules`). A clause that has nothing left to do after a call takes its
own frame off, and the frame of the callee takes its place (`next_root`, `last_call_reuses`), unless
a branch still waits that was made after the frame (`last_call_keeps`). A cut has nothing to do with
frames either: it takes branches away, and with them their claim on frames.

## What is proved

* `own_sharedStep`: for all rules, the machine with one arena makes, step for step, the steps of the
  machine in which every branch has its stack for itself (`StackRules.own`), whatever it keeps in
  the arena, if it keeps at least the frames below the highest root that is still wanted. So it may
  give back less than it could, for example because it learns late that a branch has gone.
* `next_root`, `commit_root`: where the new frame lies, if everything is given back that may be.
* `last_call_reuses`, `last_call_keeps`: when the frame of a clause is gone at its last call.
* `length_sharedAct`: the arena then ends, after each move, at the highest root that is wanted.
* `reach_attained`: to cut the arena back further would destroy a frame that a waiting branch has.
* `arena_simulates`: for rules that simulate the rules of a search branch by branch, the machine with
  one arena goes on for the search under addresses in its tree, from the start of a query
  (`arenaStands_start`) and from any state in the middle (`arenaStands_takeOver`).

## What is assumed

That a branch's state holds no address of a frame but its root. A term that points into a frame
would have to be counted as a root.

## What is not covered

Frames are given back only from the top of the arena, and are not moved. Whether every frame up to
the highest root can still be reached depends on the rules.

## Related work

D. H. D. Warren, *An Improved Prolog Implementation which Optimises Tail Recursion*, Logic
Programming Workshop, 1980, introduced last call optimisation. His note *Prolog Engine* (SRI
International, draft of 20 April 1983) has the rule as here: "one simply discards the calling goal
if it is later than the last choice point". Here it is a theorem about every search with
commitment whose branches have stacks, and "later" is the only thing that is compared.
`Machines.SharedContinuation` has the arena, without giving frames back and without commitments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.SharedContinuation
open Mettapedia.Machines.ScopedCommit (retainBottom)
open Mettapedia.Machines.CreditSimulation (Machine Simulates)

/-! ## Branches with a stack of frames -/

/-- A state and frames, the newest first. Of a branch these are its state and its stack. Of a rule
they are what the branch goes on with, and the frames that it puts on its stack. -/
structure Framed (L N : Type → Type) (S : Type) : Type where
  state : L S
  frames : List (N S)

section Rules

variable {L N : Type → Type} [Scoped L] [Scoped N] {α ε S T : Type}

instance : Scoped (Framed L N) where
  rename f b := ⟨rename f b.state, b.frames.map (rename f)⟩
  Mentions b s := Mentions b.state s ∨ ∃ g ∈ b.frames, Mentions g s
  rename_id b := by rw [Scoped.rename_id, map_rename_id]
  rename_rename g f b := by
    simp only [Scoped.rename_rename, List.map_map, Framed.mk.injEq, true_and]
    exact List.map_congr_left fun s _ => Scoped.rename_rename g f s
  mentions_rename := by
    rintro _ _ f b t (mentioned | ⟨g, member, mentioned⟩)
    · obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inl named, rfl⟩
    · obtain ⟨g', inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
      exact ⟨s, .inr ⟨g', inside, named⟩, rfl⟩
  restrict b P inside := by
    obtain ⟨state, sameState⟩ := Scoped.restrict b.state P fun s named => inside s (.inl named)
    obtain ⟨frames, sameFrames⟩ := restrict_list b.frames fun g member s named =>
      inside s (.inr ⟨g, member, named⟩)
    exact ⟨⟨state, frames⟩, by rw [sameState, sameFrames]⟩

theorem rename_framed (f : S → T) (b : Framed L N S) :
    rename f b = ⟨rename f b.state, b.frames.map (rename f)⟩ := rfl

omit [Scoped L] [Scoped N] in
/-- The frames of a stack below those that a branch puts on. -/
def Framed.onto (b : Framed L N S) (rest : List (N S)) : Framed L N S := ⟨b.state, b.frames ++ rest⟩

/-- **The rules of a language whose branches have stacks.** A rule sees the state of a branch and
its stack. It says how many frames the branch takes off, and what it does then: every branch that
goes on has the rest of the stack, with the frames on it that the rule gives. -/
abbrev StackRules (L N : Type → Type) (α ε : Type) :=
  ∀ S : Type, L S → List (N S) → ℕ × Move (Framed L N) α ε S

/-- Every branch that goes on has the rest of the stack. -/
def Move.onto (rest : List (N S)) : Move (Framed L N) α ε S → Move (Framed L N) α ε S
  | .answer a => .answer a
  | .next b => .next (b.onto rest)
  | .split xs =>
      .split (xs.map (Sum.map id fun b => b.onto (rest.map (Commitment.rename some))))
  | .fork b b' => .fork (b.onto (rest.map (Commitment.rename Inside.outer))) (b'.onto rest)
  | .commit s b => .commit s (b.onto rest)
  | .raise e => .raise e

/-- **The rules when every branch has its stack for itself.** -/
def StackRules.own (rules : StackRules L N α ε) : Rules (Framed L N) α ε := fun S b =>
  (rules S b.state b.frames).2.onto (b.frames.drop (rules S b.state b.frames).1)

/-- The rules use the names of scopes only as names. -/
def StackRules.Natural (rules : StackRules L N α ε) : Prop :=
  ∀ (S T : Type) (f : S → T) (l : L S) (frames : List (N S)),
    rules T (rename f l) (frames.map (rename f)) =
      ((rules S l frames).1, (rules S l frames).2.rename f)

theorem Move.rename_onto (f : S → T) (rest : List (N S)) (move : Move (Framed L N) α ε S) :
    (move.onto rest).rename f = (move.rename f).onto (rest.map (Commitment.rename f)) := by
  cases move with
  | answer a => rfl
  | raise e => rfl
  | next b => simp [Move.onto, Move.rename, Framed.onto, rename_framed]
  | commit s b => simp [Move.onto, Move.rename, Framed.onto, rename_framed]
  | fork b b' =>
      simp [Move.onto, Move.rename, Framed.onto, rename_framed, Function.comp_def,
        Scoped.rename_rename, Inside.map]
  | split xs =>
      simp only [Move.onto, Move.rename, List.map_map]
      refine congrArg Move.split (List.map_congr_left fun x _ => ?_)
      cases x with
      | inl a => rfl
      | inr b =>
          simp [Framed.onto, rename_framed, Function.comp_def, Scoped.rename_rename]

theorem StackRules.Natural.own {rules : StackRules L N α ε} (natural : rules.Natural) :
    rules.own.Natural := by
  intro S T f b
  simp only [StackRules.own, rename_framed]
  rw [natural S T f b.state b.frames, Move.rename_onto, List.map_drop]

end Rules

/-! ## The machine with one arena -/

/-- **A stack of branches whose own stacks lie in one arena.** Each branch has its state and the
root of its stack. A place is dead as in `Stack`. -/
structure SharedStack (L N : Type → Type) (α ε : Type) where
  found : List α
  places : List (Option (α ⊕ L Height × ℕ))
  arena : Arena (N Height)
  raised : Option ε

section Reach

variable {α β : Type}

/-- The highest root of the branches that wait. The frames up to here may still be wanted. -/
def reach : List (Option (α ⊕ β × ℕ)) → ℕ
  | [] => 0
  | none :: below => reach below
  | some (.inl _) :: below => reach below
  | some (.inr b) :: below => max b.2 (reach below)

theorem root_le_reach {l : β} {r : ℕ} {places : List (Option (α ⊕ β × ℕ))}
    (member : some (.inr (l, r)) ∈ places) : r ≤ reach places := by
  induction places with
  | nil => simp at member
  | cons p below ih =>
      rcases List.mem_cons.mp member with rfl | inside
      · exact le_max_left _ _
      · rcases p with _ | a | b
        · exact ih inside
        · exact ih inside
        · exact (ih inside).trans (le_max_right _ _)

theorem reach_le {n : ℕ} {places : List (Option (α ⊕ β × ℕ))}
    (bound : ∀ l r, some (.inr (l, r)) ∈ places → r ≤ n) : reach places ≤ n := by
  induction places with
  | nil => exact Nat.zero_le n
  | cons p below ih =>
      have others := ih fun l r member => bound l r (List.mem_cons_of_mem _ member)
      rcases p with _ | a | ⟨l, r⟩
      · exact others
      · exact others
      · exact max_le (bound l r (List.mem_cons_self ..)) others

/-- **The highest root is the root of a branch that waits.** So the arena cannot be cut back below
it without destroying the newest frame of that branch. -/
theorem reach_attained {places : List (Option (α ⊕ β × ℕ))} (some_wanted : 0 < reach places) :
    ∃ l, some (.inr (l, reach places)) ∈ places := by
  induction places with
  | nil => simp [reach] at some_wanted
  | cons p below ih =>
      rcases p with _ | a | ⟨l, r⟩
      · exact (ih some_wanted).imp fun _ => List.mem_cons_of_mem _
      · exact (ih some_wanted).imp fun _ => List.mem_cons_of_mem _
      · rcases le_total r (reach below) with less | more
        · have same : reach (some (.inr (l, r)) :: below) = reach below := max_eq_right less
          rw [same] at some_wanted ⊢
          exact (ih some_wanted).imp fun _ => List.mem_cons_of_mem _
        · have same : reach (some (.inr (l, r)) :: below) = r := max_eq_left more
          exact ⟨l, by rw [same]; exact List.mem_cons_self ..⟩

theorem reach_append (above below : List (Option (α ⊕ β × ℕ))) :
    reach (above ++ below) = max (reach above) (reach below) := by
  induction above with
  | nil => simp [reach]
  | cons p above ih =>
      rcases p with _ | a | b <;> simp [reach, ih, max_assoc]

/-- A commitment takes claims on frames away and makes none. -/
theorem reach_release (s : Height) (places : List (Option (α ⊕ β × ℕ))) :
    reach (s.release places) ≤ reach places :=
  reach_le fun _ _ member => root_le_reach (mem_release member)

end Reach

section Machine

variable {L N : Type → Type} [Scoped L] [Scoped N] {α ε : Type}

omit [Scoped L] [Scoped N] in
/-- The arena before frames are put on the stack with root `c`, while the branches in `below` wait.
`keep` says how many frames stay, if so many are wanted and so many are there. -/
def makeRoom (keep : ℕ → ℕ → ℕ) (below : List (Option (α ⊕ L Height × ℕ))) (c : ℕ)
    (arena : Arena (N Height)) : Arena (N Height) :=
  retainBottom (keep (max (reach below) c) arena.length) arena

/-- Put the branches of a split among the waiting branches, with their frames in the arena, the last
branch first. -/
def placeShared (c j : ℕ) : List (α ⊕ Framed L N (Option Height)) → Arena (N Height) →
    List (Option (α ⊕ L Height × ℕ)) × Arena (N Height)
  | [], arena => ([], arena)
  | .inl a :: xs, arena =>
      let later := placeShared c j xs arena
      (some (.inl a) :: later.1, later.2)
  | .inr b :: xs, arena =>
      let later := placeShared c j xs arena
      let put := Arena.put later.2 c (b.frames.map (rename (heights.inSplit j)))
      (some (.inr (rename (heights.inSplit j) b.state, put.2)) :: later.1, put.1)

/-- What a move makes of the state, when `c` is the root of what is left of the stack of the branch
that runs. -/
def sharedAct (keep : ℕ → ℕ → ℕ) (found : List α) (raised : Option ε)
    (below : List (Option (α ⊕ L Height × ℕ))) (arena : Arena (N Height)) (c : ℕ) :
    Move (Framed L N) α ε Height → SharedStack L N α ε
  | .answer a => ⟨found ++ [a], below, arena, raised⟩
  | .next b =>
      let put := Arena.put (makeRoom keep below c arena) c b.frames
      ⟨found, some (.inr (b.state, put.2)) :: below, put.1, raised⟩
  | .split xs =>
      let placed := placeShared c below.length xs (makeRoom keep below c arena)
      ⟨found, placed.1 ++ below, placed.2, raised⟩
  | .fork b b' =>
      let second := Arena.put (makeRoom keep below c arena) c b'.frames
      let first := Arena.put second.1 c (b.frames.map (rename (heights.inFork below.length)))
      ⟨found, some (.inr (rename (heights.inFork below.length) b.state, first.2)) ::
        some (.inr (b'.state, second.2)) :: below, first.1, raised⟩
  | .commit s b =>
      let put := Arena.put (makeRoom keep (s.release below) c arena) c b.frames
      ⟨found, some (.inr (b.state, put.2)) :: s.release below, put.1, raised⟩
  | .raise e => ⟨found, [], arena, some e⟩

/-- **One step of the machine with one arena.** The rule sees the stack of the branch, takes frames
off, and the frames it puts on go to the arena. -/
def sharedStep (keep : ℕ → ℕ → ℕ) (rules : List α → StackRules L N α ε)
    (m : SharedStack L N α ε) : SharedStack L N α ε :=
  match m.places with
  | [] => m
  | none :: below => ⟨m.found, below, m.arena, m.raised⟩
  | some (.inl a) :: below => ⟨m.found ++ [a], below, m.arena, m.raised⟩
  | some (.inr (l, root)) :: below =>
      let rule := rules m.found Height l (m.arena.expand root)
      sharedAct keep m.found m.raised below m.arena (m.arena.pop rule.1 root) rule.2

/-! ## What every branch has for itself -/

omit [Scoped L] [Scoped N] in
/-- A branch with its frames in place of the root of its stack. -/
def withFrames (arena : Arena (N Height)) : α ⊕ L Height × ℕ → α ⊕ Framed L N Height :=
  Sum.map id fun b => ⟨b.1, arena.expand b.2⟩

omit [Scoped L] [Scoped N] in
/-- The state in which every branch has its stack for itself. -/
def SharedStack.own (m : SharedStack L N α ε) : Stack α (Framed L N Height) ε :=
  ⟨m.found, m.places.map (Option.map (withFrames m.arena)), m.raised⟩

omit [Scoped L] [Scoped N] in
/-- The states of the machine: frames refer to older frames, and every root lies in the arena. -/
structure SharedStack.Fits (m : SharedStack L N α ε) : Prop where
  valid : m.arena.Valid
  inside : reach m.places ≤ m.arena.length

omit [Scoped L] [Scoped N] in
/-- The waiting branches do not see what happens above the highest of their roots. -/
theorem withFrames_congr {arena arena' : Arena (N Height)}
    {places : List (Option (α ⊕ L Height × ℕ))}
    (same : ∀ r ≤ reach places, Arena.expand arena' r = arena.expand r) :
    places.map (Option.map (withFrames arena')) = places.map (Option.map (withFrames arena)) := by
  refine List.map_congr_left fun p member => ?_
  rcases p with _ | a | ⟨l, r⟩
  · rfl
  · rfl
  · simp only [Option.map_some, withFrames, Sum.map_inr, same r (root_le_reach member)]

omit [Scoped L] [Scoped N] in
theorem makeRoom_spec {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    {arena : Arena (N Height)} (valid : arena.Valid) {below : List (Option (α ⊕ L Height × ℕ))}
    (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length) :
    Arena.Valid (makeRoom keep below c arena) ∧
      max (reach below) c ≤ (makeRoom keep below c arena).length ∧
      ∀ r ≤ max (reach below) c, Arena.expand (makeRoom keep below c arena) r = arena.expand r := by
  have wanted : max (reach below) c ≤ arena.length := max_le belowIn cIn
  have kept := enough _ _ wanted
  refine ⟨arena.valid_retain valid _, ?_, fun r less => ?_⟩
  · rw [makeRoom, length_retain]
    exact le_min kept wanted
  · exact arena.expand_retain (less.trans kept) (less.trans wanted)

theorem vacate_map {X Y : Type} (f : X → Y) (x : ℕ) (places : List (Option X)) :
    vacate x (places.map (Option.map f)) = (vacate x places).map (Option.map f) := by
  induction places with
  | nil => rfl
  | cons p below ih => by_cases here : below.length = x <;> simp [vacate, here, ih]

theorem release_map {X Y : Type} (f : X → Y) (s : Height) (places : List (Option X)) :
    s.release (places.map (Option.map f)) = (s.release places).map (Option.map f) := by
  cases s with
  | upFrom x => simp [Height.release, retainBottom, List.map_drop]
  | only x =>
      by_cases top : places.length = x + 1
      · simp [Height.release, top]
      · simp [Height.release, top, vacate_map]

theorem placeShared_spec {c : ℕ} (j : ℕ) {arena : Arena (N Height)} (valid : arena.Valid)
    (cIn : c ≤ arena.length) (xs : List (α ⊕ Framed L N (Option Height))) :
    Arena.Valid (placeShared c j xs arena).2 ∧
      arena.length ≤ (placeShared c j xs arena).2.length ∧
      (∀ r ≤ arena.length, Arena.expand (placeShared c j xs arena).2 r = arena.expand r) ∧
      reach (placeShared c j xs arena).1 ≤ (placeShared c j xs arena).2.length ∧
      (placeShared c j xs arena).1.map (Option.map (withFrames (placeShared c j xs arena).2)) =
        xs.map fun x => some (renameItem (heights.inSplit j)
          (x.map id fun b => b.onto ((arena.expand c).map (rename some)))) := by
  induction xs with
  | nil => exact ⟨valid, le_rfl, fun _ _ => rfl, Nat.zero_le _, rfl⟩
  | cons x xs ih =>
      obtain ⟨valid', more, old, inside, same⟩ := ih
      cases x with
      | inl a =>
          refine ⟨valid', more, old, inside, ?_⟩
          simp only [placeShared, List.map_cons, same]
          rfl
      | inr b =>
          obtain ⟨valid'', top, new, length, others⟩ := Arena.put_spec _ valid' (cIn.trans more)
            (b.frames.map (rename (heights.inSplit j)))
          refine ⟨valid'', ?_, fun r less => ?_, max_le top (inside.trans ?_), ?_⟩
          · simp only [placeShared, length]
            omega
          · exact (others r (less.trans more)).trans (old r less)
          · simp only [placeShared, length]
            omega
          · simp only [placeShared, List.map_cons, List.cons.injEq]
            refine ⟨?_, ?_⟩
            · simp only [Option.map_some, withFrames, Sum.map_inr, new, old c cIn, renameItem_inr,
                rename_framed, Framed.onto, List.map_append, List.map_map, Function.comp_def,
                Scoped.rename_rename, Naming.inSplit]
              rw [show (fun x : N Height => rename (fun x => x) x) = id from
                funext fun x => Scoped.rename_id x, List.map_id]
            · rw [← same]
              exact withFrames_congr fun r less => others r (less.trans inside)

/-- **A move with one arena is the move with stacks of one's own.** -/
theorem own_sharedAct {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l) {found : List α}
    {raised : Option ε} {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (valid : arena.Valid) (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length)
    (move : Move (Framed L N) α ε Height) {rules : List α → Rules (Framed L N) α ε}
    {b : Framed L N Height} (is : rules found Height b = move.onto (arena.expand c)) :
    (sharedAct keep found raised below arena c move).own =
        stackStep rules
          ⟨found, some (.inr b) :: below.map (Option.map (withFrames arena)), raised⟩ ∧
      (sharedAct keep found raised below arena c move).Fits := by
  cases move with
  | answer a =>
      simp only [stackStep, is, Move.onto]
      exact ⟨rfl, valid, belowIn⟩
  | raise e =>
      simp only [stackStep, is, Move.onto]
      exact ⟨rfl, valid, Nat.zero_le _⟩
  | next p =>
      obtain ⟨valid', room, same⟩ := makeRoom_spec enough valid belowIn cIn
      obtain ⟨valid'', top, new, length, others⟩ := Arena.put_spec _ valid'
        ((le_max_right _ _).trans room) p.frames
      have low : reach below ≤ (makeRoom keep below c arena).length := (le_max_left _ _).trans room
      refine ⟨?_, valid'', max_le top (low.trans ?_)⟩
      · simp only [stackStep, is, Move.onto, sharedAct, SharedStack.own, List.map_cons,
          Option.map_some, withFrames, Sum.map_inr, new, same c (le_max_right _ _), Framed.onto]
        refine congrArg (fun l => Stack.mk found (_ :: l) raised)
          (withFrames_congr fun r less => ?_)
        exact (others r (less.trans low)).trans (same r (less.trans (le_max_left _ _)))
      · simp only [sharedAct, length]
        omega
  | commit s p =>
      have fewer := (reach_release s below).trans belowIn
      obtain ⟨valid', room, same⟩ := makeRoom_spec enough valid fewer cIn
      obtain ⟨valid'', top, new, length, others⟩ := Arena.put_spec _ valid'
        ((le_max_right _ _).trans room) p.frames
      have low := (le_max_left _ _).trans room
      refine ⟨?_, valid'', max_le top (low.trans ?_)⟩
      · simp only [stackStep, is, Move.onto, sharedAct, SharedStack.own, List.map_cons,
          Option.map_some, withFrames, Sum.map_inr, new, same c (le_max_right _ _), Framed.onto]
        refine congrArg (fun l => Stack.mk found (_ :: l) raised) ?_
        refine Eq.trans ?_ (release_map (withFrames arena) s below).symm
        refine withFrames_congr fun r less => ?_
        exact (others r (less.trans low)).trans (same r (less.trans (le_max_left _ _)))
      · simp only [sharedAct, length]
        omega
  | fork p q =>
      obtain ⟨valid', room, same⟩ := makeRoom_spec enough valid belowIn cIn
      obtain ⟨valid₂, top₂, new₂, length₂, others₂⟩ := Arena.put_spec _ valid'
        ((le_max_right _ _).trans room) q.frames
      have low : reach below ≤ (makeRoom keep below c arena).length := (le_max_left _ _).trans room
      have cLow : c ≤ (makeRoom keep below c arena).length := (le_max_right _ _).trans room
      obtain ⟨valid₁, top₁, new₁, length₁, others₁⟩ := Arena.put_spec _ valid₂
        (show c ≤ _ by rw [length₂]; omega) (p.frames.map (rename (heights.inFork below.length)))
      refine ⟨?_, valid₁, max_le top₁ (max_le (top₂.trans ?_) (low.trans ?_))⟩
      · simp only [stackStep, is, Move.onto, sharedAct, SharedStack.own, List.map_cons,
          Option.map_some, withFrames, Sum.map_inr, new₁, others₁ _ top₂, new₂, others₂ c cLow,
          same c (le_max_right _ _), Framed.onto, List.length_map, rename_framed, List.map_append,
          List.map_map, Function.comp_def, Scoped.rename_rename, Naming.inFork]
        rw [show (fun x : N Height => rename (fun x => x) x) = id from
          funext fun x => Scoped.rename_id x, List.map_id]
        refine congrArg (fun l => Stack.mk found (_ :: _ :: l) raised)
          (withFrames_congr fun r less => ?_)
        exact (others₁ r (by rw [length₂]; omega)).trans
          ((others₂ r (less.trans low)).trans (same r (less.trans (le_max_left _ _))))
      · simp only [sharedAct, length₁]
        omega
      · simp only [sharedAct, length₁, length₂]
        omega
  | split xs =>
      obtain ⟨valid', room, same⟩ := makeRoom_spec enough valid belowIn cIn
      have low : reach below ≤ (makeRoom keep below c arena).length := (le_max_left _ _).trans room
      obtain ⟨valid'', more, old, inside, placed⟩ := placeShared_spec below.length valid'
        ((le_max_right _ _).trans room) xs
      refine ⟨?_, valid'', ?_⟩
      · simp only [stackStep, is, Move.onto, sharedAct, SharedStack.own, List.map_append, placed,
          same c (le_max_right _ _), List.length_map, List.map_map, Function.comp_def]
        refine congrArg (fun l => Stack.mk found (_ ++ l) raised)
          (withFrames_congr fun r less => ?_)
        exact (old r (less.trans low)).trans (same r (less.trans (le_max_left _ _)))
      · simp only [sharedAct, reach_append]
        exact max_le inside (low.trans more)

/-- **One arena for the frames of all branches.** For all rules, a step of the machine is the step
of the machine in which every branch has its stack for itself. What the machine gives back is up to
it, as long as it keeps the frames up to the highest root that is still wanted. -/
theorem own_sharedStep {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (rules : List α → StackRules L N α ε) {m : SharedStack L N α ε} (fits : m.Fits) :
    (sharedStep keep rules m).own = stackStep (fun found => (rules found).own) m.own ∧
      (sharedStep keep rules m).Fits := by
  rcases m with ⟨found, _ | ⟨_ | a | ⟨l, root⟩, below⟩, arena, raised⟩
  · exact ⟨rfl, fits⟩
  · exact ⟨rfl, fits.valid, fits.inside⟩
  · exact ⟨rfl, fits.valid, fits.inside⟩
  · obtain ⟨valid, inside⟩ := fits
    have rootIn : root ≤ arena.length := (le_max_left _ _).trans inside
    have belowIn : reach below ≤ arena.length := (le_max_right _ _).trans inside
    obtain ⟨frames, low⟩ :=
      arena.expand_pop valid (rules found Height l (arena.expand root)).1 rootIn
    exact own_sharedAct enough valid belowIn (low.trans rootIn) _
      (by simp only [StackRules.own, frames])

/-- Whole runs. -/
theorem own_sharedSteps {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (rules : List α → StackRules L N α ε) (n : ℕ) {m : SharedStack L N α ε} (fits : m.Fits) :
    ((sharedStep keep rules)^[n] m).own =
        (stackStep fun found => (rules found).own)^[n] m.own ∧
      ((sharedStep keep rules)^[n] m).Fits := by
  induction n generalizing m with
  | zero => exact ⟨rfl, fits⟩
  | succ n ih =>
      obtain ⟨one, fits'⟩ := own_sharedStep enough rules fits
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← one]
      exact ih fits'

/-- The stack of branches with one arena, as a machine. -/
def sharedMachine (keep : ℕ → ℕ → ℕ) (rules : List α → StackRules L N α ε) :
    Machine (SharedStack L N α ε) (List α × Option ε) where
  next m :=
    match m.places with
    | [] => none
    | _ :: _ => some (sharedStep keep rules m)
  seen m := (m.found, m.raised)

/-- **The machine with one arena goes on for the machine in which every branch has its stack for
itself**, step for step. -/
theorem shared_simulates {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (rules : List α → StackRules L N α ε) :
    Simulates (sharedMachine keep rules) (stackMachine fun found => (rules found).own) 1
      fun _ m y => m.Fits ∧ m.own = y where
  seen := by
    rintro _ m _ ⟨-, rfl⟩
    rfl
  next := by
    rintro k m _ m' ⟨fits, rfl⟩ one
    obtain ⟨same, fits'⟩ := own_sharedStep enough rules fits
    rcases shape : m.places with _ | ⟨p, below⟩
    · simp [sharedMachine, shape] at one
    · have moved : sharedStep keep rules m = m' := by simpa [sharedMachine, shape] using one
      subst moved
      refine ⟨1, _, k, ?_, ⟨fits', rfl⟩, by omega⟩
      rw [Machine.run_one, same]
      simp only [stackMachine, SharedStack.own, shape, List.map_cons]
  stop := by
    rintro k m _ ⟨-, rfl⟩ stopped
    refine ⟨0, _, rfl, ?_, rfl⟩
    rcases shape : m.places with _ | ⟨p, below⟩
    · simp only [stackMachine, SharedStack.own, shape, List.map_nil]
    · simp [sharedMachine, shape] at stopped

end Machine

/-! ## Where a new frame lies -/

section LastCall

variable {L N : Type → Type} [Scoped L] [Scoped N] {α ε : Type}

/-- Give back everything that may be given back. -/
abbrev keepWanted (wanted _there : ℕ) : ℕ := wanted

/-- Give nothing back. -/
abbrev keepAll (_wanted there : ℕ) : ℕ := there

/-- **Where the new frame lies**: right above the highest root that is still wanted, that of a
waiting branch or that of the rest of the stack. -/
theorem next_root {found : List α} {raised : Option ε}
    {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length) (l : L Height)
    (frame : N Height) :
    (sharedAct keepWanted found raised below arena c (.next ⟨l, [frame]⟩)).places =
      some (.inr (l, max (reach below) c + 1)) :: below := by
  simp only [sharedAct, Arena.put, makeRoom, length_retain, keepWanted]
  rw [min_eq_left (max_le belowIn cIn)]

/-- After a commitment the branches that are gone want nothing any more. -/
theorem commit_root {found : List α} {raised : Option ε}
    {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length) (s : Height)
    (l : L Height) (frame : N Height) :
    (sharedAct keepWanted found raised below arena c (.commit s ⟨l, [frame]⟩)).places =
      some (.inr (l, max (reach (s.release below)) c + 1)) :: s.release below := by
  simp only [sharedAct, Arena.put, makeRoom, length_retain, keepWanted]
  rw [min_eq_left (max_le ((reach_release s below).trans belowIn) cIn)]

omit [Scoped L] [Scoped N] in
/-- **A last call uses the place of the frame of its clause again**, or a lower one, when no branch
waits whose root is as high: `root` is the address of the frame, and `parent` of the one below. -/
theorem last_call_reuses {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (valid : arena.Valid) {root parent : ℕ} {frame : N Height}
    (own : arena.read root = some (frame, parent)) (free : reach below < root) :
    max (reach below) parent + 1 ≤ root := by
  obtain ⟨-, -, less⟩ := arena.read_bounds valid own
  omega

omit [Scoped L] [Scoped N] in
/-- **It does not when such a branch waits**: the frame stays, and the new one lies above it. -/
theorem last_call_keeps {below : List (Option (α ⊕ L Height × ℕ))} {root parent : ℕ}
    (wanted : root ≤ reach below) : root < max (reach below) parent + 1 := by
  omega

/-! ### How much room the frames take -/

omit [Scoped L] [Scoped N] in
theorem length_makeRoom {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length) :
    (makeRoom keepWanted below c arena).length = max (reach below) c := by
  rw [makeRoom, length_retain]
  exact min_eq_left (max_le belowIn cIn)

theorem length_placeShared {c j : ℕ} {arena : Arena (N Height)} (cIn : c ≤ arena.length)
    (xs : List (α ⊕ Framed L N (Option Height))) :
    (placeShared c j xs arena).2.length =
      max (reach (placeShared c j xs arena).1) arena.length := by
  induction xs with
  | nil => exact (max_eq_right (Nat.zero_le _)).symm
  | cons x xs ih =>
      cases x with
      | inl a => exact ih
      | inr b =>
          have inside : c ≤ (placeShared c j xs arena).2.length :=
            ih ▸ cIn.trans (le_max_right _ _)
          have law := Arena.length_put _ inside (b.frames.map (rename (heights.inSplit j)))
          simp only [placeShared, reach, law, ih, max_assoc]

/-- **How much room the frames take.** If everything is given back that may be, then after each move
the arena ends at the highest root that is wanted, or, when the branch goes on nowhere, at what was
left of its stack. No shorter arena would do, by `reach_attained`. -/
theorem length_sharedAct {found : List α} {raised : Option ε}
    {below : List (Option (α ⊕ L Height × ℕ))} {arena : Arena (N Height)}
    (belowIn : reach below ≤ arena.length) {c : ℕ} (cIn : c ≤ arena.length)
    {move : Move (Framed L N) α ε Height} (no_answer : ∀ a, move ≠ .answer a)
    (no_error : ∀ e, move ≠ .raise e) :
    (sharedAct keepWanted found raised below arena c move).arena.length =
      max (reach (sharedAct keepWanted found raised below arena c move).places) c := by
  have room := length_makeRoom belowIn cIn
  have rest : c ≤ (makeRoom keepWanted below c arena).length := room ▸ le_max_right _ _
  cases move with
  | answer a => exact absurd rfl (no_answer a)
  | raise e => exact absurd rfl (no_error e)
  | next b => simp only [sharedAct, reach, Arena.length_put _ rest, room, max_assoc]
  | commit s b =>
      have room' := length_makeRoom ((reach_release s below).trans belowIn) cIn
      have rest' : c ≤ (makeRoom keepWanted (s.release below) c arena).length :=
        room' ▸ le_max_right _ _
      simp only [sharedAct, reach, Arena.length_put _ rest', room', max_assoc]
  | fork b b' =>
      have second := Arena.length_put _ rest b'.frames
      have rest' : c ≤ (Arena.put (makeRoom keepWanted below c arena) c b'.frames).1.length :=
        second ▸ rest.trans (le_max_right _ _)
      simp only [sharedAct, reach, Arena.length_put _ rest', second, room, max_assoc]
  | split xs => simp only [sharedAct, reach_append, length_placeShared rest, room, max_assoc]

end LastCall

/-! ## The whole way to the search by addresses -/

section Whole

variable {L N B : Type → Type} [Scoped L] [Scoped N] [Scoped B] {α ε : Type}
  {stands : ∀ S : Type, Framed L N S → List (α ⊕ B S) → Prop}
  {credit : ∀ S : Type, Framed L N S → ℕ} {nested : ℕ → Framed L N Height → Prop} {s : ℕ}

variable (stands credit nested s) in
/-- **How a machine with one arena stands for a search** whose scopes are nodes of the search tree.
The stack of each branch is read out of the arena; the branches wait at heights, and scopes are
compared by the branches that they cover; each branch stands for branches of the search as `stands`
says. What is left dead on the stack, and the credit of the branches, may be spent on steps that are
none of the search. The rules of the two do not appear. -/
def ArenaStands : ℕ → SharedStack L N α ε → Progress (List ℕ) α (B (List ℕ)) ε → Prop :=
  Simulates.Through 1 (fun _ m y => m.Fits ∧ m.own = y)
    (Simulates.Through 2
      (fun k m v => Stacked nested m.search.pending ∧ heights.view m.search = v ∧ dead m.places ≤ k)
      (Simulates.Through s
        (fun k v' v => v'.found = v.found ∧ v'.raised = v.raised ∧
          (∃ sizes, Waits (stands Cover) v'.waiting sizes v.waiting) ∧ credits credit v'.waiting ≤ k)
        fun _ v c => Apart c.pending ∧ addresses.view c = v))

/-- **The whole way.** A simulation of branches is enough: the machine that keeps the stacks of all
branches in one arena, and takes heights for scopes, then goes on for the search. -/
theorem arena_simulates {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    {fast : List α → StackRules L N α ε} {rules : List α → Rules B α ε}
    (natural : ∀ found, (fast found).Natural) (nesting : ∀ found, Nesting (fast found).own nested)
    (names : ∀ found, (rules found).Natural)
    (sim : BranchSimulation (fun found => (fast found).own) rules stands credit s)
    (positive : 0 < s) :
    Simulates (sharedMachine keep fast) (progressMachine addresses rules) (2 * s)
      (ArenaStands stands credit nested s) := by
  have chain := (shared_simulates enough fast).comp
    ((stack_simulates (fun found => (natural found).own) nesting).comp
      ((sim.simulates positive).comp
        (search_simulates_progress addresses_lawful names (addresses_keep names))))
  rwa [Nat.one_mul, Nat.mul_one] at chain

/-! ### From the start of a query -/

omit [Scoped B] in
/-- One branch that knows one scope, the whole search. Its frames lie in the arena. -/
def SharedStack.start (b : Framed L N Unit) : SharedStack L N α ε :=
  let put := Arena.put [] 0 (b.frames.map (rename fun _ => .upFrom 0))
  ⟨[], [some (.inr (rename (fun _ => .upFrom 0) b.state, put.2))], put.1, none⟩

/-- One branch that knows one scope, the whole search. -/
def Progress.start (b : B Unit) : Progress (List ℕ) α (B (List ℕ)) ε :=
  ⟨[], [([], .inr (rename (fun _ => []) b))], none⟩

theorem arenaStands_start
    (renamed : ∀ {S T : Type} (f : S → T) {b : Framed L N S} {xs : List (α ⊕ B S)},
      stands S b xs → stands T (rename f b) (xs.map (renameItem f)))
    {b : Framed L N Unit} {b' : B Unit} (here : stands Unit b [.inr b'])
    (inside : nested 0 (rename (fun _ => .upFrom 0) b)) :
    ArenaStands stands credit nested s (2 * credit Cover (rename (fun _ => (true, [])) b))
      (.start b : SharedStack L N α ε) (.start b') := by
  obtain ⟨valid, top, whole, -, -⟩ := Arena.put_spec ([] : Arena (N Height)) trivial (root := 0)
    le_rfl (b.frames.map (rename fun _ => .upFrom 0))
  have own : (SharedStack.start b : SharedStack L N α ε).own =
      ⟨[], [some (.inr (rename (fun _ => .upFrom 0) b))], none⟩ := by
    have same : withFrames (α := α) _ (.inr (rename (fun _ => .upFrom 0) b.state, _)) =
        .inr (rename (fun _ => .upFrom 0) b) := congrArg (fun frames => Sum.inr
      (⟨rename (fun _ => .upFrom 0) b.state, frames⟩ : Framed L N Height))
      (whole.trans (List.append_nil _))
    exact congrArg (fun x => (⟨[], [some x], none⟩ : Stack α (Framed L N Height) ε)) same
  have fits : (SharedStack.start b : SharedStack L N α ε).Fits := ⟨valid, max_le top (Nat.zero_le _)⟩
  refine ⟨_, 0, 2 * credit Cover (rename (fun _ => (true, [])) b), ⟨fits, own⟩,
    ⟨⟨[], [.inr (rename (fun _ => (true, [])) b)], none⟩, 0,
      credit Cover (rename (fun _ => (true, [])) b), ⟨?_, ?_, le_rfl⟩,
      ⟨⟨[], [.inr (rename (fun _ => (true, [])) b')], none⟩,
        credit Cover (rename (fun _ => (true, [])) b), 0,
        ⟨rfl, rfl, ⟨[1], .alone (fun _ => true) (renamed _ here)⟩, by simp [credits]⟩,
        ⟨?_, ?_⟩, by omega⟩, by omega⟩, by omega⟩
  · refine stacked_cons.mpr ⟨by simp [tagged], ?_, List.Pairwise.nil, by simp [tagged]⟩
    rintro _ ⟨rfl⟩
    exact inside
  · simp only [Naming.view, Stack.search, tagged, Naming.viewPending, renameItem_inr,
      Scoped.rename_rename]
    rfl
  · refine apart_start _ ?_
    rintro _ ⟨rfl⟩ s mentioned
    obtain ⟨_, -, rfl⟩ := Scoped.mentions_rename mentioned
    rfl
  · simp only [Naming.view, Progress.start, Naming.viewPending, renameItem_inr,
      Scoped.rename_rename]
    rfl

/-! ### From any state of the search -/

omit [Scoped N] in
/-- **A stack of branches of the search, held in another form**, in which no branch has frames. -/
def SharedStack.takeOver (r : Reading B L) (m : Stack α (B Height) ε) : SharedStack L N α ε :=
  ⟨m.found, m.places.map (Option.map (Sum.map id fun b => (r.read b, 0))), [], m.raised⟩

theorem tagged_map {X Y : Type} (f : X → Y) (places : List (Option X)) :
    tagged (places.map (Option.map f)) = (tagged places).map fun e => (e.1, f e.2) := by
  induction places with
  | nil => rfl
  | cons p below ih => cases p <;> simp [tagged, ih]

/-- **The machine may take over in the middle**, from any state in which a stack of branches of the
search can be, with everything that waits there. `inside` are the scopes that the search keeps
nested, `nested` those of the machine. -/
theorem arenaStands_takeOver (r : Reading B L)
    (itself : ∀ b : B Cover, stands Cover ⟨r.read b, []⟩ [.inr b])
    {inside : ℕ → B Height → Prop} (below : ∀ {j b}, inside j b → ∀ s, Mentions b s → s.Below j)
    (kept : ∀ {j b}, inside j b → nested j ⟨r.read b, []⟩) {m : Stack α (B Height) ε}
    (stacked : Stacked inside m.search.pending) :
    ArenaStands stands credit nested s
      (dead m.places + 2 * credits credit ((heights.view m.search).waiting.map
        (Sum.map id fun b => (⟨r.read b, []⟩ : Framed L N Cover))))
      (.takeOver r m) m.search.readdress := by
  let r' : Reading B (Framed L N) :=
    ⟨fun b => ⟨r.read b, []⟩, fun f b => by rw [rename_framed, r.rename_read]; rfl⟩
  have own : (SharedStack.takeOver r m : SharedStack L N α ε).own =
      ⟨m.found, m.places.map (Option.map (r'.item id)), m.raised⟩ := by
    refine congrArg (fun places => (⟨m.found, places, m.raised⟩ : Stack α (Framed L N Height) ε)) ?_
    rw [SharedStack.takeOver, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    rcases p with _ | a | b <;> rfl
  have fits : (SharedStack.takeOver r m : SharedStack L N α ε).Fits := by
    refine ⟨trivial, reach_le fun l root member => ?_⟩
    obtain ⟨p, -, same⟩ := List.mem_map.mp member
    rcases p with _ | a | b
    · cases same
    · cases same
    · cases same
      exact le_rfl
  have search : (⟨m.found, m.places.map (Option.map (r'.item id)), m.raised⟩ :
      Stack α (Framed L N Height) ε).search = m.search.map r' id := by
    simp only [Stack.search, Progress.map, tagged_map, List.map_id]
  refine ⟨_, 0, dead m.places + 2 * credits credit ((heights.view m.search).waiting.map
      (r'.item id)), ⟨fits, own⟩,
    ⟨(heights.view m.search).map r' id, dead m.places,
      credits credit ((heights.view m.search).waiting.map (r'.item id)), ⟨?_, ?_, ?_⟩,
      ⟨heights.view m.search, credits credit ((heights.view m.search).waiting.map (r'.item id)), 0,
        ⟨List.map_id _, rfl, ⟨_, Waits.of_reading r' itself heights m.search.pending⟩, le_rfl⟩,
        ⟨apart_readdress below stacked, view_readdress _⟩, by omega⟩, le_rfl⟩, ?_⟩
  · rw [search]
    refine ⟨List.pairwise_map.mpr stacked.descending, fun j b member => ?_⟩
    obtain ⟨⟨j', x⟩, waits, same⟩ := List.mem_map.mp member
    rcases x with a | b'
    · cases same
    · cases same
      exact kept (stacked.nested _ b' waits)
  · rw [search, view_map]
  · simp only [dead, List.countP_map]
    refine le_of_eq (List.countP_congr fun p _ => ?_)
    cases p <;> rfl
  · rw [Nat.zero_add, Nat.one_mul]
    exact le_rfl

end Whole

/-! ## Axioms -/

#print axioms StackRules.Natural.own
#print axioms reach_attained
#print axioms placeShared_spec
#print axioms own_sharedAct
#print axioms own_sharedStep
#print axioms own_sharedSteps
#print axioms shared_simulates
#print axioms next_root
#print axioms commit_root
#print axioms last_call_reuses
#print axioms last_call_keeps
#print axioms length_sharedAct
#print axioms arena_simulates
#print axioms arenaStands_start
#print axioms arenaStands_takeOver

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
