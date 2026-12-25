module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchPolicy
public import Mettapedia.Machines.ScopedCommit
public import Mathlib.Tactic

/-!
# Depth-first search with commitment

A search with commitment is a depth-first search in which a branch may, besides ending, answering or
splitting, *commit* to a part of the search: every other branch that waits in that part is
forgotten, and the branch goes on alone there. A cut, the condition of an if-then-else, negation as
failure and `once` are commitments to different parts.

## Parts of the search are names

What a branch does next is a `Move`. The rules of a language (`Rules`) compute it from the state of
the branch, and a state may mention parts of the search, its *scopes*. A split makes a new scope,
and the rules can do nothing with a scope but pass it on and commit to it (`Rules.Natural`). So the
same rules run under any `Naming` of the parts:

* `addresses`: a scope is a node of the search tree, given by its address, and a commitment forgets
  the waiting branches below that node. This is the definition of commitment. Without commitments it
  is the tree's depth-first search (`step_ofSpace`).
* `heights`: a scope is a segment of the stack of waiting branches, given by a height. This is how
  machines implement a commitment.

## What is proved

* `view_step`: a step reads and changes only the `view` of its state, in which a scope is the list
  of the waiting branches that it covers. This holds of every naming with four laws
  (`Naming.Lawful`) at every state that `Naming.Fits`. So two states with one view have one future,
  whatever their names (`view_steps`).
* `addresses_keep`, `heights_keep`: every step keeps a condition under which the state fits. For
  addresses the condition (`Apart`) holds from the start of a search, for all natural rules. For
  heights (`Stacked`) the scopes that a state mentions have to be nested (`Nesting`): what comes
  later in the state mentions no scope younger than one committed to before.
* `search_stackStep`: a stack on which a branch that is forgotten in the middle leaves a dead place,
  so that the heights noted above it stay right, is the search under heights; only the step that
  takes a dead place away is no step of the search. `dead_stackStep_le`: a step leaves at most one.
* `view_readdress`, `apart_readdress`: a state under heights can be given addresses. It keeps its
  view, so that the search under addresses goes on from it.
* `view_map`, `act_map`: a way to read the states of one search as states of another (`Reading`)
  commutes with forgetting the names.

## What is assumed

That the rules are natural, and for heights that their scopes nest. Both are proved for a language
where it is defined.

## What is not covered

Only depth-first search commits here. The theorems compare namings of one search; they do not say
which commitments a language should make.

## Related work

The cut of Prolog as a node of the search tree is due to E. Börger, *A logical operational semantics
of full Prolog, Part I*, CSL 1989, LNCS 440; see E. Börger and D. Rosenzweig, *A mathematical
definition of full Prolog*, Science of Computer Programming 24(3), 1995. That a stack implements
this tree has been checked by machine by G. Schellhorn and W. Ahrendt, *Reasoning about Abstract
State Machines: The WAM Case Study*, Journal of Universal Computer Science 3(4), 1997, for the cut
of a clause; their section 5.2.3 finds that the cut points of a state have to be ordered as they lie
in the stack, which is `Nesting` here. Not found there are the local commitments of conditions, the
dead places, and rules that do not know how their scopes are named, with one theorem for all namings
in place of a relation between two.

Commitment by the height of a choice stack is `Machines.ScopedCommit.retainBottom`.
`Languages.MeTTa.SearchStateStack` commits by the names of the scopes that a waiting branch lists;
there a scope is one name from the start, while here a naming is chosen for rules that do not know
it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## States that mention parts of the search -/

/-- States that mention parts of the search, their scopes. `rename` gives the scopes other names. A
state holds nothing of the names but the scopes it mentions (`restrict`). -/
class Scoped (B : Type → Type) where
  rename : {S T : Type} → (S → T) → B S → B T
  Mentions : {S : Type} → B S → S → Prop
  rename_id : ∀ {S : Type} (b : B S), rename id b = b
  rename_rename : ∀ {S T U : Type} (g : T → U) (f : S → T) (b : B S),
    rename g (rename f b) = rename (g ∘ f) b
  mentions_rename : ∀ {S T : Type} {f : S → T} {b : B S} {t : T},
    Mentions (rename f b) t → ∃ s, Mentions b s ∧ f s = t
  restrict : ∀ {S : Type} (b : B S) (P : S → Prop), (∀ s, Mentions b s → P s) →
    ∃ b' : B {s // P s}, rename Subtype.val b' = b

export Scoped (rename Mentions)

section Renaming

variable {B : Type → Type} [Scoped B] {S T U : Type}

/-- Renamings that agree on the scopes a state mentions rename it alike. -/
theorem rename_congr {f g : S → T} {b : B S} (agree : ∀ s, Mentions b s → f s = g s) :
    rename f b = rename g b := by
  obtain ⟨b', rfl⟩ := Scoped.restrict b (fun s => f s = g s) agree
  rw [Scoped.rename_rename, Scoped.rename_rename]
  congr 1
  funext s
  exact s.2

theorem rename_eq_self {f : S → S} {b : B S} (agree : ∀ s, Mentions b s → f s = s) :
    rename f b = b := (rename_congr agree).trans (Scoped.rename_id b)

/-- Renaming a state that may wait as an answer. -/
def renameItem {α : Type} (f : S → T) : α ⊕ B S → α ⊕ B T := Sum.map id (rename f)

@[simp] theorem renameItem_inl {α : Type} (f : S → T) (a : α) :
    renameItem (B := B) f (.inl a) = .inl a := rfl

@[simp] theorem renameItem_inr {α : Type} (f : S → T) (b : B S) :
    renameItem (α := α) f (.inr b) = .inr (rename f b) := rfl

theorem renameItem_renameItem {α : Type} (g : T → U) (f : S → T) (x : α ⊕ B S) :
    renameItem g (renameItem f x) = renameItem (g ∘ f) x := by
  cases x <;> simp [Scoped.rename_rename]

theorem renameItem_congr {α : Type} {f g : S → T} {x : α ⊕ B S}
    (agree : ∀ b, x = .inr b → ∀ s, Mentions b s → f s = g s) :
    renameItem f x = renameItem g x := by
  cases x with
  | inl a => rfl
  | inr b => exact congrArg Sum.inr (rename_congr (agree b rfl))

theorem map_rename_id (l : List (B S)) : l.map (rename id) = l :=
  (List.map_congr_left fun b _ => Scoped.rename_id b).trans (List.map_id' l)

/-- A list whose items mention only scopes in `P` is a list over the scopes in `P`. -/
theorem restrict_list {P : S → Prop} (l : List (B S)) (inside : ∀ b ∈ l, ∀ s, Mentions b s → P s) :
    ∃ l' : List (B {s // P s}), l'.map (rename Subtype.val) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
      obtain ⟨b', rfl⟩ := Scoped.restrict b P (inside b (List.mem_cons_self ..))
      obtain ⟨l', rfl⟩ := ih fun c member => inside c (List.mem_cons_of_mem _ member)
      exact ⟨b' :: l', rfl⟩

end Renaming

/-! ## What a branch does next -/

/-- The scopes that the first of two branches can name: those its parent mentioned, the whole split
it comes from, its own part of it, and the part of the second branch. -/
inductive Inside (S : Type) : Type where
  | outer (scope : S)
  | whole
  | first
  | second

/-- Renaming the scopes of the parent. -/
def Inside.map {S T : Type} (f : S → T) : Inside S → Inside T
  | .outer s => .outer (f s)
  | .whole => .whole
  | .first => .first
  | .second => .second

/-- **What a branch does next.** `answer`: it ends with an answer. `next`: it goes on. `split`: it
goes on as these branches, in this order, or ends if there are none; they may name the split as a
new scope, `none`. `fork`: it goes on as the first branch, and the second waits; the first may name
the parts of this split. `commit`: every branch that waits in the scope is forgotten and the branch
goes on. `raise`: the whole search stops with an error. -/
inductive Move (B : Type → Type) (α ε S : Type) : Type where
  | answer (a : α)
  | next (state : B S)
  | split (branches : List (α ⊕ B (Option S)))
  | fork (first : B (Inside S)) (second : B S)
  | commit (scope : S) (state : B S)
  | raise (error : ε)

section Moves

variable {B : Type → Type} [Scoped B] {α ε S T : Type}

def Move.rename (f : S → T) : Move B α ε S → Move B α ε T
  | .answer a => .answer a
  | .next b => .next (Commitment.rename f b)
  | .split xs => .split (xs.map (renameItem (Option.map f)))
  | .fork b b' => .fork (Commitment.rename (Inside.map f) b) (Commitment.rename f b')
  | .commit s b => .commit (f s) (Commitment.rename f b)
  | .raise e => .raise e

end Moves

/-- The rules of a language: what a branch does next, whatever the names of the scopes are. -/
abbrev Rules (B : Type → Type) (α ε : Type) := ∀ S : Type, B S → Move B α ε S

/-- Rules use the names of scopes only as names: a state with other names makes the move with these
names. -/
def Rules.Natural {B : Type → Type} [Scoped B] {α ε : Type} (rules : Rules B α ε) : Prop :=
  ∀ (S T : Type) (f : S → T) (b : B S), rules T (rename f b) = (rules S b).rename f

section Mentioned

variable {B : Type → Type} [Scoped B] {α ε S : Type} {rules : Rules B α ε}

/-- The state after a move that names nothing new mentions only what the state mentioned. -/
theorem Rules.Natural.mentions_next (natural : rules.Natural) {b b' : B S}
    (move : rules S b = .next b') {s : S} (mentioned : Mentions b' s) : Mentions b s := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have moved := natural _ _ Subtype.val c
  rw [same, move] at moved
  cases there : rules _ c with
  | next c' =>
      rw [there] at moved
      simp only [Move.rename, Move.next.injEq] at moved
      subst moved
      obtain ⟨u, _, rfl⟩ := Scoped.mentions_rename mentioned
      exact u.2
  | _ => rw [there] at moved; simp [Move.rename] at moved

/-- A branch of a split names the split, or what the state mentioned. -/
theorem Rules.Natural.mentions_split (natural : rules.Natural) {b : B S}
    {xs : List (α ⊕ B (Option S))} (move : rules S b = .split xs) {b' : B (Option S)}
    (member : .inr b' ∈ xs) {s : S} (mentioned : Mentions b' (some s)) : Mentions b s := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have moved := natural _ _ Subtype.val c
  rw [same, move] at moved
  cases there : rules _ c with
  | split ys =>
      rw [there] at moved
      simp only [Move.rename, Move.split.injEq] at moved
      subst moved
      obtain ⟨y, _, shape⟩ := List.mem_map.mp member
      cases y with
      | inl a => simp at shape
      | inr d =>
          simp only [renameItem_inr, Sum.inr.injEq] at shape
          subst shape
          obtain ⟨o, _, named⟩ := Scoped.mentions_rename mentioned
          obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp named
          exact u.2
  | _ => rw [there] at moved; simp [Move.rename] at moved

theorem Rules.Natural.mentions_fork_first (natural : rules.Natural) {b b'' : B S}
    {b' : B (Inside S)} (move : rules S b = .fork b' b'') {s : S}
    (mentioned : Mentions b' (.outer s)) : Mentions b s := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have moved := natural _ _ Subtype.val c
  rw [same, move] at moved
  cases there : rules _ c with
  | fork d d' =>
      rw [there] at moved
      simp only [Move.rename, Move.fork.injEq] at moved
      obtain ⟨rfl, _⟩ := moved
      obtain ⟨o, _, named⟩ := Scoped.mentions_rename mentioned
      cases o with
      | outer u =>
          simp only [Inside.map, Inside.outer.injEq] at named
          subst named
          exact u.2
      | _ => simp [Inside.map] at named
  | _ => rw [there] at moved; simp [Move.rename] at moved

theorem Rules.Natural.mentions_fork_second (natural : rules.Natural) {b b'' : B S}
    {b' : B (Inside S)} (move : rules S b = .fork b' b'') {s : S}
    (mentioned : Mentions b'' s) : Mentions b s := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have moved := natural _ _ Subtype.val c
  rw [same, move] at moved
  cases there : rules _ c with
  | fork d d' =>
      rw [there] at moved
      simp only [Move.rename, Move.fork.injEq] at moved
      obtain ⟨_, rfl⟩ := moved
      obtain ⟨u, _, rfl⟩ := Scoped.mentions_rename mentioned
      exact u.2
  | _ => rw [there] at moved; simp [Move.rename] at moved

/-- A branch commits only to a scope that its state mentioned, and goes on with such scopes. -/
theorem Rules.Natural.mentions_commit (natural : rules.Natural) {b b' : B S} {s : S}
    (move : rules S b = .commit s b') :
    Mentions b s ∧ ∀ s', Mentions b' s' → Mentions b s' := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have moved := natural _ _ Subtype.val c
  rw [same, move] at moved
  cases there : rules _ c with
  | commit u d =>
      rw [there] at moved
      simp only [Move.rename, Move.commit.injEq] at moved
      obtain ⟨rfl, rfl⟩ := moved
      refine ⟨u.2, fun s' mentioned => ?_⟩
      obtain ⟨u', _, rfl⟩ := Scoped.mentions_rename mentioned
      exact u'.2
  | _ => rw [there] at moved; simp [Move.rename] at moved

end Mentioned

/-! ## The search under a naming of its parts -/

/-- How the parts of a search are named. A waiting branch carries a tag. `covers s t`: the branch
with tag `t` waits in the scope `s`. `child t i later`: the tag of branch `i` of a split made at
`t`, when `later` branches of the split wait after it. `whole t`, `first t`, `second t`: the split
made at `t`, and its parts if it has two. `kept t s`: the tag with which the branch at `t` goes on
after it has committed to `s`. -/
structure Naming (T S : Type) where
  covers : S → T → Bool
  child : T → ℕ → ℕ → T
  whole : T → S
  first : T → S
  second : T → S
  kept : T → S → T

/-- A search in progress: the answers found, in order; the branches that wait, the next one first;
and the error that stopped it, if one did. -/
structure Progress (T α β ε : Type) where
  found : List α
  pending : List (T × (α ⊕ β))
  raised : Option ε

section Step

variable {B : Type → Type} [Scoped B] {α ε T S : Type} (N : Naming T S)

/-- The names, at `t`, of the scopes a branch of a split can name. -/
def Naming.inSplit (t : T) : Option S → S
  | none => N.whole t
  | some s => s

/-- The names, at `t`, of the scopes the first branch of a fork can name. -/
def Naming.inFork (t : T) : Inside S → S
  | .outer s => s
  | .whole => N.whole t
  | .first => N.first t
  | .second => N.second t

/-- The branches of a split made at `t`, with their tags; the first of them is branch `i`. -/
def Naming.place (t : T) : ℕ → List (α ⊕ B (Option S)) → List (T × (α ⊕ B S))
  | _, [] => []
  | i, x :: xs =>
      (N.child t i xs.length, renameItem (N.inSplit t) x) :: Naming.place t (i + 1) xs

/-- What a move of the branch at `t` makes of the search, when `rest` waits after it. -/
def Naming.act (found : List α) (raised : Option ε) (t : T) (rest : List (T × (α ⊕ B S))) :
    Move B α ε S → Progress T α (B S) ε
  | .answer a => ⟨found ++ [a], rest, raised⟩
  | .next b => ⟨found, (t, .inr b) :: rest, raised⟩
  | .split xs => ⟨found, N.place t 0 xs ++ rest, raised⟩
  | .fork b b' =>
      ⟨found, (N.child t 0 1, .inr (rename (N.inFork t) b)) :: (N.child t 1 0, .inr b') :: rest,
        raised⟩
  | .commit s b =>
      ⟨found, (N.kept t s, .inr b) :: rest.filter fun e => !N.covers s e.1, raised⟩
  | .raise e => ⟨found, [], some e⟩

/-- **One step of the search.** An answer that waits is recorded; a branch makes its move. The rules
may depend on the answers found so far. -/
def step (rules : List α → Rules B α ε) (c : Progress T α (B S) ε) : Progress T α (B S) ε :=
  match c.pending with
  | [] => c
  | (_, .inl a) :: rest => ⟨c.found ++ [a], rest, c.raised⟩
  | (t, .inr b) :: rest => N.act c.found c.raised t rest (rules c.found S b)

end Step

/-! ### Tree addresses -/

/-- **Commitment by tree address.** A scope is a node of the search tree, and the branches that wait
in it are those below the node. -/
def addresses : Naming (List ℕ) (List ℕ) where
  covers s w := decide (s <+: w)
  child w i _ := w ++ [i]
  whole w := w
  first w := w ++ [0]
  second w := w ++ [1]
  kept w _ := w

/-! ### Heights of the stack -/

/-- A segment of the stack of waiting branches: all from a height upwards, or the one at a
height. -/
inductive Height : Type where
  | upFrom (height : ℕ)
  | only (height : ℕ)
  deriving DecidableEq, Repr

/-- **Commitment by height.** The tag of a branch is the number of places below it. A commitment to
one place takes the place away if it is the topmost; otherwise the place has to stay, empty, so that
the heights of the branches above it stay what they are. -/
def heights : Naming ℕ Height where
  covers
    | .upFrom x, j => decide (x ≤ j)
    | .only x, j => decide (x = j)
  child j _ later := j + later
  whole j := .upFrom j
  first j := .upFrom (j + 1)
  second j := .only j
  kept
    | j, .upFrom x => min x j
    | j, .only x => if j = x + 1 then x else j

/-! ## The search without names -/

/-- What a scope is to the rest of the run: whether it covers the branch that mentions it, and which
of the branches that wait after that one. -/
abbrev Cover := Bool × List Bool

/-- A search in progress without the names of its parts. -/
structure Seen (B : Type → Type) (α ε : Type) where
  found : List α
  waiting : List (α ⊕ B Cover)
  raised : Option ε

/-- Leave out the places that are marked. -/
def strike {X : Type} : List Bool → List X → List X
  | true :: marks, _ :: xs => strike marks xs
  | false :: marks, x :: xs => x :: strike marks xs
  | _, xs => xs

/-- The cover of a scope after the marked branches are gone. -/
def Cover.strike (marks : List Bool) (c : Cover) : Cover := (c.1, Commitment.strike marks c.2)

section View

variable {B : Type → Type} [Scoped B] {α ε T S : Type} (N : Naming T S)

/-- What a scope covers, seen from the branch `t` above `below`. -/
def Naming.cover (t : T) (below : List T) (s : S) : Cover :=
  (N.covers s t, below.map (N.covers s))

/-- The waiting branches without the names of their scopes. -/
def Naming.viewPending : List (T × (α ⊕ B S)) → List (α ⊕ B Cover)
  | [] => []
  | (t, x) :: rest => renameItem (N.cover t (rest.map Prod.fst)) x :: Naming.viewPending rest

/-- **The view of a search**: everything but the names. Each scope that a branch mentions is given
as the list of the waiting branches that it covers. -/
def Naming.view (c : Progress T α (B S) ε) : Seen B α ε :=
  ⟨c.found, N.viewPending c.pending, c.raised⟩

/-- Forget the marked branches. -/
def strikeWaiting : List Bool → List (α ⊕ B Cover) → List (α ⊕ B Cover)
  | true :: marks, _ :: xs => strikeWaiting marks xs
  | false :: marks, x :: xs => renameItem (Cover.strike marks) x :: strikeWaiting marks xs
  | _, xs => xs

/-- The cover of a scope seen from a branch of a split, when `later` branches of the split wait
after it and `n` others after these. -/
def splitCover (n later : ℕ) : Option Cover → Cover
  | none => (true, List.replicate later true ++ List.replicate n false)
  | some c => (c.1, List.replicate later c.1 ++ c.2)

/-- The cover of a scope seen from the first branch of a fork. -/
def forkCover (n : ℕ) : Inside Cover → Cover
  | .outer c => (c.1, c.1 :: c.2)
  | .whole => (true, true :: List.replicate n false)
  | .first => (true, false :: List.replicate n false)
  | .second => (false, true :: List.replicate n false)

/-- The branches of a split, seen above `n` others. -/
def splitSeen (n : ℕ) : List (α ⊕ B (Option Cover)) → List (α ⊕ B Cover)
  | [] => []
  | x :: xs => renameItem (splitCover n xs.length) x :: splitSeen n xs

/-- What a move makes of a search without names. -/
def Seen.act (found : List α) (raised : Option ε) (rest : List (α ⊕ B Cover)) :
    Move B α ε Cover → Seen B α ε
  | .answer a => ⟨found ++ [a], rest, raised⟩
  | .next b => ⟨found, .inr b :: rest, raised⟩
  | .split xs => ⟨found, splitSeen rest.length xs ++ rest, raised⟩
  | .fork b b' => ⟨found, .inr (rename (forkCover rest.length) b) :: .inr b' :: rest, raised⟩
  | .commit c b => ⟨found, .inr (rename (Cover.strike c.2) b) :: strikeWaiting c.2 rest, raised⟩
  | .raise e => ⟨found, [], some e⟩

/-- **One step of the search without names.** -/
def viewStep (rules : List α → Rules B α ε) (v : Seen B α ε) : Seen B α ε :=
  match v.waiting with
  | [] => v
  | .inl a :: rest => ⟨v.found ++ [a], rest, v.raised⟩
  | .inr b :: rest => Seen.act v.found v.raised rest (rules v.found Cover b)

end View

/-! ### Forgetting the names commutes with steps -/

/-- What a naming must say of the two parts of a fork, and of a split about its branches. -/
structure Naming.Lawful {T S : Type} (N : Naming T S) : Prop where
  whole_child : ∀ t i later, N.covers (N.whole t) (N.child t i later) = true
  first_first : ∀ t, N.covers (N.first t) (N.child t 0 1) = true
  first_second : ∀ t, N.covers (N.first t) (N.child t 1 0) = false
  second_first : ∀ t, N.covers (N.second t) (N.child t 0 1) = false
  second_second : ∀ t, N.covers (N.second t) (N.child t 1 0) = true

theorem addresses_lawful : addresses.Lawful where
  whole_child w i _ := by simp [addresses]
  first_first w := by simp [addresses]
  first_second w := by simp [addresses]
  second_first w := by simp [addresses]
  second_second w := by simp [addresses]

theorem heights_lawful : heights.Lawful where
  whole_child j i later := by simp [heights]
  first_first j := by simp [heights]
  first_second j := by simp [heights]
  second_first j := by simp [heights]
  second_second j := by simp [heights]

/-- The conditions under which the branch `b` at `t`, above `below`, can split and commit without a
confusion of names: the split it makes covers none of the branches below, a scope it mentions covers
a branch of the split exactly when it covered `b`, and after a commitment the scopes that are left
cover the branch that goes on as they covered `b`. -/
structure Naming.Fits {B : Type → Type} [Scoped B] {α ε T S : Type} (N : Naming T S)
    (rules : Rules B α ε) (t : T) (below : List T) (b : B S) : Prop where
  whole_below : ∀ u ∈ below, N.covers (N.whole t) u = false
  first_below : ∀ u ∈ below, N.covers (N.first t) u = false
  second_below : ∀ u ∈ below, N.covers (N.second t) u = false
  child : ∀ s, Mentions b s → ∀ i later, N.covers s (N.child t i later) = N.covers s t
  kept : ∀ s b', rules S b = .commit s b' → ∀ s', Mentions b' s' →
    N.covers s' (N.kept t s) = N.covers s' t

section ViewStep

variable {B : Type → Type} [Scoped B] {α ε T S : Type} {N : Naming T S}

theorem length_viewPending (l : List (T × (α ⊕ B S))) :
    (N.viewPending l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [Naming.viewPending, ih]

/-- The view tells whether a branch waits. -/
theorem view_waiting (c : Progress T α (B S) ε) : (N.view c).waiting = [] ↔ c.pending = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
  exact iff_of_eq (congrArg (· = 0) (length_viewPending c.pending))

theorem strike_map {X Y : Type} (p : X → Bool) (q : X → Y) (l : List X) :
    strike (l.map p) (l.map q) = (l.filter fun x => !p x).map q := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [strike, h, ih]

/-- Forgetting the branches a scope covers, seen without names. -/
theorem viewPending_filter (s : S) (l : List (T × (α ⊕ B S))) :
    N.viewPending (l.filter fun e => !N.covers s e.1) =
      strikeWaiting (l.map fun e => N.covers s e.1) (N.viewPending l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      obtain ⟨t, x⟩ := e
      cases h : N.covers s t with
      | true => simp [Naming.viewPending, strikeWaiting, h, ih]
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, ite_true, List.map_cons,
            Naming.viewPending, strikeWaiting, ih, renameItem_renameItem]
          congr 1
          refine congrArg (fun f => renameItem f x) (funext fun s' => ?_)
          simp only [Naming.cover, Function.comp_def, Cover.strike, List.map_map, Prod.mk.injEq,
            true_and]
          exact (strike_map (fun e : T × (α ⊕ B S) => N.covers s e.1)
            (fun e => N.covers s' e.1) l).symm

theorem place_tags (p : T → Bool) (t : T) (c : Bool) (same : ∀ i later, p (N.child t i later) = c)
    (xs : List (α ⊕ B (Option S))) (i : ℕ) :
    ((N.place t i xs).map Prod.fst).map p = List.replicate xs.length c := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [Naming.place, same, ih, List.replicate_succ]

/-- The branches of a split, seen without names. -/
theorem viewPending_place (lawful : N.Lawful) (t : T) (rest : List (T × (α ⊕ B S)))
    (whole_below : ∀ u ∈ rest.map Prod.fst, N.covers (N.whole t) u = false)
    (xs : List (α ⊕ B (Option S)))
    (child : ∀ b, .inr b ∈ xs → ∀ s, Mentions b (some s) → ∀ i later,
      N.covers s (N.child t i later) = N.covers s t) (i : ℕ) :
    N.viewPending (N.place t i xs ++ rest) =
      splitSeen rest.length
          (xs.map (renameItem (Option.map (N.cover t (rest.map Prod.fst))))) ++
        N.viewPending rest := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [Naming.place, List.cons_append, Naming.viewPending, List.map_cons, splitSeen,
        ih (fun b member => child b (List.mem_cons_of_mem _ member)), renameItem_renameItem,
        List.length_map, List.cons.injEq, and_true]
      refine renameItem_congr fun b shape o mentioned => ?_
      subst shape
      have whole : (rest.map Prod.fst).map (N.covers (N.whole t)) =
          List.replicate rest.length false := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun c member => ?_⟩
        obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
        exact whole_below u inside
      cases o with
      | none =>
          simp only [Function.comp_apply, Naming.inSplit, Naming.cover, Option.map_none, splitCover,
            lawful.whole_child, List.map_append, whole,
            place_tags (N.covers (N.whole t)) t true (lawful.whole_child t)]
      | some s =>
          have old := child b (List.mem_cons_self ..) s mentioned
          simp only [Function.comp_apply, Naming.inSplit, Naming.cover, Option.map_some, splitCover,
            old, List.map_append, place_tags (N.covers s) t (N.covers s t) old]

/-- **A step changes only the view, and depends only on the view.** -/
theorem view_step (lawful : N.Lawful) {rules : List α → Rules B α ε}
    (natural : ∀ found, (rules found).Natural) (c : Progress T α (B S) ε)
    (fits : ∀ t b rest, c.pending = (t, .inr b) :: rest →
      N.Fits (rules c.found) t (rest.map Prod.fst) b) :
    N.view (step N rules c) = viewStep rules (N.view c) := by
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩
  · rfl
  · rfl
  · have fit := fits t b rest rfl
    dsimp only at fit
    simp only [step, viewStep, Naming.view, Naming.viewPending, renameItem_inr,
      natural found _ _ (N.cover t (rest.map Prod.fst)) b]
    cases move : rules found S b with
    | answer a => rfl
    | next b' => rfl
    | raise e => rfl
    | split xs =>
        simp only [Naming.act, Move.rename, Seen.act, length_viewPending]
        rw [viewPending_place lawful t rest fit.whole_below xs
          (fun b' member s mentioned =>
            fit.child s ((natural found).mentions_split move member mentioned))]
    | fork b₁ b₂ =>
        have below : ∀ s, (∀ u ∈ rest.map Prod.fst, N.covers s u = false) →
            (rest.map Prod.fst).map (N.covers s) = List.replicate rest.length false := by
          intro s none
          rw [List.eq_replicate_iff]
          refine ⟨by simp, fun c member => ?_⟩
          obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
          exact none u inside
        simp only [Naming.act, Move.rename, Seen.act, length_viewPending, Naming.viewPending,
          renameItem_inr, Scoped.rename_rename, List.map_cons, Seen.mk.injEq, List.cons.injEq,
          Sum.inr.injEq, true_and, and_true]
        refine ⟨rename_congr fun o mentioned => ?_, rename_congr fun s mentioned => ?_⟩
        · cases o with
          | outer s =>
              have old := fit.child s ((natural found).mentions_fork_first move mentioned)
              simp only [Function.comp_apply, Naming.inFork, Naming.cover, Inside.map, forkCover,
                old, List.map_cons]
          | whole =>
              simp only [Function.comp_apply, Naming.inFork, Naming.cover, Inside.map, forkCover,
                lawful.whole_child, List.map_cons, below _ fit.whole_below]
          | first =>
              simp only [Function.comp_apply, Naming.inFork, Naming.cover, Inside.map, forkCover,
                lawful.first_first, lawful.first_second, List.map_cons, below _ fit.first_below]
          | second =>
              simp only [Function.comp_apply, Naming.inFork, Naming.cover, Inside.map, forkCover,
                lawful.second_first, lawful.second_second, List.map_cons,
                below _ fit.second_below]
        · have old := fit.child s ((natural found).mentions_fork_second move mentioned)
          simp only [Naming.cover, old]
    | commit s b' =>
        simp only [Naming.act, Move.rename, Seen.act, Naming.viewPending, renameItem_inr,
          Scoped.rename_rename, viewPending_filter, Seen.mk.injEq, List.cons.injEq, Sum.inr.injEq,
          true_and, and_true]
        refine ⟨rename_congr fun s' mentioned => ?_, ?_⟩
        · simp only [Function.comp_apply, Naming.cover, Cover.strike,
            fit.kept s b' move s' mentioned, Prod.mk.injEq, true_and, List.map_map]
          exact (strike_map (fun e : T × (α ⊕ B S) => N.covers s e.1)
            (fun e => N.covers s' e.1) rest).symm
        · simp only [Naming.cover, List.map_map, Function.comp_def]

theorem mem_place {t : T} {e : T × (α ⊕ B S)} {xs : List (α ⊕ B (Option S))} {i : ℕ}
    (member : e ∈ N.place t i xs) :
    ∃ j later, ∃ x ∈ xs, i ≤ j ∧ later < xs.length ∧
      e = (N.child t j later, renameItem (N.inSplit t) x) := by
  induction xs generalizing i with
  | nil => simp [Naming.place] at member
  | cons x xs ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨i, xs.length, x, List.mem_cons_self .., le_rfl, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨j, later, y, inside, above, lt, rfl⟩ := ih member
        exact ⟨j, later, y, List.mem_cons_of_mem _ inside, Nat.le_of_succ_le above,
          Nat.lt_succ_of_lt lt, rfl⟩

end ViewStep

/-! ### Whole runs -/

/-- `Good` is kept by every step, and under it no names are confused. -/
structure Naming.Keeps {B : Type → Type} [Scoped B] {α ε T S : Type} (N : Naming T S)
    (rules : List α → Rules B α ε) (Good : Progress T α (B S) ε → Prop) : Prop where
  step : ∀ c, Good c → Good (Commitment.step N rules c)
  fits : ∀ c, Good c → ∀ t b rest, c.pending = (t, .inr b) :: rest →
    N.Fits (rules c.found) t (rest.map Prod.fst) b

/-- **What the view shows decides the whole future.** -/
theorem view_steps {B : Type → Type} [Scoped B] {α ε T S : Type} {N : Naming T S}
    (lawful : N.Lawful) {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {Good : Progress T α (B S) ε → Prop} (keeps : N.Keeps rules Good) (n : ℕ) :
    ∀ c, Good c → Good ((step N rules)^[n] c) ∧
      N.view ((step N rules)^[n] c) = (viewStep rules)^[n] (N.view c) := by
  induction n with
  | zero => exact fun c good => ⟨good, rfl⟩
  | succ n ih =>
      intro c good
      obtain ⟨good', same⟩ := ih (step N rules c) (keeps.step c good)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ⟨good', by rw [same, view_step lawful natural c (keeps.fits c good)]⟩

/-! ### Tree addresses are never confused -/

section Addresses

variable {B : Type → Type} [Scoped B] {α ε : Type}

/-- What tree addresses keep: no branch waits at or below the node of an earlier one, and a branch
mentions no node below its own. -/
structure Apart (pending : List (List ℕ × (α ⊕ B (List ℕ)))) : Prop where
  disjoint : pending.Pairwise fun e e' => ¬ e.1 <+: e'.1
  above : ∀ w b, (w, .inr b) ∈ pending → ∀ s, Mentions b s → w <+: s → s = w

theorem apart_cons {w : List ℕ} {x : α ⊕ B (List ℕ)} {rest : List (List ℕ × (α ⊕ B (List ℕ)))} :
    Apart ((w, x) :: rest) ↔ (∀ e ∈ rest, ¬ w <+: e.1) ∧
      (∀ b, x = .inr b → ∀ s, Mentions b s → w <+: s → s = w) ∧ Apart rest := by
  constructor
  · rintro ⟨disjoint, above⟩
    obtain ⟨first, others⟩ := List.pairwise_cons.mp disjoint
    exact ⟨first, fun b shape => above w b (shape ▸ List.mem_cons_self ..), others,
      fun w' b member => above w' b (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨first, mentions, others⟩
    refine ⟨List.pairwise_cons.mpr ⟨first, others.disjoint⟩, fun w' b member => ?_⟩
    rcases List.mem_cons.mp member with same | member
    · obtain ⟨rfl, shape⟩ := Prod.mk.inj same
      exact mentions b shape.symm
    · exact others.above w' b member

theorem Apart.filter {pending : List (List ℕ × (α ⊕ B (List ℕ)))} (apart : Apart pending)
    (p : List ℕ × (α ⊕ B (List ℕ)) → Bool) : Apart (pending.filter p) :=
  ⟨apart.disjoint.filter p, fun w b member => apart.above w b (List.mem_filter.mp member).1⟩

/-- A single branch that mentions only the whole search. -/
theorem apart_start (x : α ⊕ B (List ℕ)) (mentions : ∀ b, x = .inr b → ∀ s, Mentions b s → s = []) :
    Apart [(([] : List ℕ), x)] :=
  apart_cons.mpr ⟨by simp, fun b shape s mentioned _ => mentions b shape s mentioned,
    ⟨List.Pairwise.nil, by simp⟩⟩

private theorem child_not_above {w u v : List ℕ} (outside : ¬ w <+: u) : ¬ w ++ v <+: u :=
  fun inside => outside ((List.prefix_append w v).trans inside)

private theorem child_mentions {w s : List ℕ} {i : ℕ} (above : w <+: s → s = w) :
    ¬ w ++ [i] <+: s := fun inside => by
  have same := above ((List.prefix_append w [i]).trans inside)
  subst same
  have := inside.length_le
  simp at this

theorem apart_place {w : List ℕ} {rest : List (List ℕ × (α ⊕ B (List ℕ)))} (apart : Apart rest)
    (below : ∀ e ∈ rest, ¬ w <+: e.1) (xs : List (α ⊕ B (Option (List ℕ))))
    (above : ∀ b, .inr b ∈ xs → ∀ s, Mentions b (some s) → w <+: s → s = w) (i : ℕ) :
    Apart (addresses.place w i xs ++ rest) := by
  induction xs generalizing i with
  | nil => exact apart
  | cons x xs ih =>
      refine apart_cons.mpr ⟨fun e member => ?_, fun b shape s mentioned => ?_,
        ih (fun b member => above b (List.mem_cons_of_mem _ member)) (i + 1)⟩
      · rcases List.mem_append.mp member with member | member
        · obtain ⟨j, later, y, _, le, _, rfl⟩ := mem_place member
          intro inside
          have same := inside.eq_of_length (by simp [addresses])
          simp only [addresses, List.append_cancel_left_eq, List.cons.injEq, and_true] at same
          omega
        · exact child_not_above (below e member)
      · refine fun inside => absurd inside (child_mentions ?_)
        cases x with
        | inl a => simp at shape
        | inr b' =>
            simp only [renameItem_inr, Sum.inr.injEq] at shape
            subst shape
            obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
            cases o with
            | none => exact fun _ => rfl
            | some s => exact above b' (List.mem_cons_self ..) s named

/-- **Under tree addresses no names are ever confused**, whatever the rules are. -/
theorem addresses_keep {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural) :
    addresses.Keeps rules fun c => Apart c.pending where
  step := by
    rintro ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩ apart
    · exact apart
    · exact (apart_cons.mp apart).2.2
    · obtain ⟨below, above, others⟩ := apart_cons.mp apart
      replace above := above b rfl
      simp only [step]
      cases move : rules found _ b with
      | answer a => exact others
      | raise e => exact ⟨List.Pairwise.nil, by simp [Naming.act]⟩
      | next b' =>
          refine apart_cons.mpr ⟨below, ?_, others⟩
          rintro _ ⟨rfl⟩ s mentioned
          exact above s ((natural found).mentions_next move mentioned)
      | split xs =>
          exact apart_place others below xs (fun b' member s mentioned =>
            above s ((natural found).mentions_split move member mentioned)) 0
      | fork b₁ b₂ =>
          refine apart_cons.mpr ⟨fun e member => ?_, ?_, apart_cons.mpr
            ⟨fun e member => child_not_above (below e member), ?_, others⟩⟩
          · rcases List.mem_cons.mp member with rfl | member
            · simp [addresses]
            · exact child_not_above (below e member)
          · rintro _ ⟨rfl⟩ s mentioned inside
            obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
            cases o with
            | outer s =>
                exact absurd inside
                  (child_mentions (above s ((natural found).mentions_fork_first move named)))
            | whole => exact absurd inside (child_mentions fun _ => rfl)
            | first => rfl
            | second => simp [addresses, Naming.inFork] at inside
          · rintro _ ⟨rfl⟩ s mentioned inside
            exact absurd inside
              (child_mentions (above s ((natural found).mentions_fork_second move mentioned)))
      | commit s b' =>
          refine apart_cons.mpr
            ⟨fun e member => below e (List.mem_filter.mp member).1, ?_, others.filter _⟩
          rintro _ ⟨rfl⟩ s' mentioned
          exact above s' (((natural found).mentions_commit move).2 s' mentioned)
  fits := by
    rintro ⟨found, pending, raised⟩ apart w b rest shape
    dsimp only at shape apart ⊢
    subst shape
    obtain ⟨below, above, _⟩ := apart_cons.mp apart
    replace above := above b rfl
    have outside : ∀ u ∈ rest.map Prod.fst, ¬ w <+: u := by
      intro u member
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      exact below e inside
    refine ⟨fun u member => ?_, fun u member => ?_, fun u member => ?_,
      fun s mentioned i later => ?_, fun _ _ _ _ _ => rfl⟩
    · simpa [addresses] using outside u member
    · simpa [addresses] using child_not_above (v := [0]) (outside u member)
    · simpa [addresses] using child_not_above (v := [1]) (outside u member)
    · have apart : s ≠ w ++ [i] := by
        rintro rfl
        exact child_mentions (above _ mentioned) (List.prefix_refl _)
      simp [addresses, List.prefix_concat_iff, apart]

end Addresses

/-! ### Heights are never confused if scopes are nested -/

/-- The scopes that a branch with `j` places below it may mention. -/
def Height.Below (j : ℕ) : Height → Prop
  | .upFrom x => x ≤ j
  | .only x => x < j

/-- `nested j b` is a condition on a branch `b` with `j` places below it. A move of that branch
keeps it if the states after the move satisfy it at the heights where they then wait. -/
def Move.Keeps {B : Type → Type} [Scoped B] {α ε : Type} (nested : ℕ → B Height → Prop) (j : ℕ) :
    Move B α ε Height → Prop
  | .answer _ => True
  | .next b => nested j b
  | .split xs => ∀ b, .inr b ∈ xs → ∀ later,
      nested (j + later) (Commitment.rename (heights.inSplit j) b)
  | .fork b₁ b₂ => nested (j + 1) (Commitment.rename (heights.inFork j) b₁) ∧ nested j b₂
  | .commit s b => nested (heights.kept j s) b
  | .raise _ => True

/-- **Nested scopes.** The condition `nested` implies that the scopes a branch mentions lie in the
stack as it is, and every move keeps it. A commitment gives up the places above its scope, so what
the branch does afterwards may mention no younger scope. -/
structure Nesting {B : Type → Type} [Scoped B] {α ε : Type} (rules : Rules B α ε)
    (nested : ℕ → B Height → Prop) : Prop where
  below : ∀ {j b}, nested j b → ∀ s, Mentions b s → s.Below j
  move : ∀ {j b}, nested j b → (rules Height b).Keeps nested j

theorem kept_le (j : ℕ) (s : Height) : heights.kept j s ≤ j := by
  cases s with
  | upFrom x => simp [heights]
  | only x =>
      simp only [heights]
      split <;> omega

/-- More places below stay when there were more. -/
theorem kept_mono {j j' : ℕ} (le : j ≤ j') {s : Height} (below : s.Below j) :
    heights.kept j s ≤ heights.kept j' s := by
  cases s with
  | upFrom x =>
      simp only [heights]
      omega
  | only x =>
      simp only [Height.Below] at below
      simp only [heights]
      split <;> split <;> omega

theorem Height.Below.mono {j j' : ℕ} (le : j ≤ j') {s : Height} (below : s.Below j) :
    s.Below j' := by
  cases s <;> simp only [Height.Below] at below ⊢ <;> omega

section Heights

variable {B : Type → Type} [Scoped B] {α ε : Type} {nested : ℕ → B Height → Prop}

/-- What heights keep: the branches wait at descending heights, and the scopes of each are
nested. -/
structure Stacked (nested : ℕ → B Height → Prop) (pending : List (ℕ × (α ⊕ B Height))) :
    Prop where
  descending : pending.Pairwise fun e e' => e'.1 < e.1
  nested : ∀ j b, (j, .inr b) ∈ pending → nested j b

omit [Scoped B] in
theorem stacked_cons {j : ℕ} {x : α ⊕ B Height} {rest : List (ℕ × (α ⊕ B Height))} :
    Stacked nested ((j, x) :: rest) ↔ (∀ e ∈ rest, e.1 < j) ∧
      (∀ b, x = .inr b → nested j b) ∧ Stacked nested rest := by
  constructor
  · rintro ⟨descending, inside⟩
    obtain ⟨first, others⟩ := List.pairwise_cons.mp descending
    exact ⟨first, fun b shape => inside j b (shape ▸ List.mem_cons_self ..), others,
      fun j' b member => inside j' b (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨first, inside, others⟩
    refine ⟨List.pairwise_cons.mpr ⟨first, others.descending⟩, fun j' b member => ?_⟩
    rcases List.mem_cons.mp member with same | member
    · obtain ⟨rfl, shape⟩ := Prod.mk.inj same
      exact inside b shape.symm
    · exact others.nested j' b member

omit [Scoped B] in
theorem Stacked.filter {pending : List (ℕ × (α ⊕ B Height))} (stacked : Stacked nested pending)
    (p : ℕ × (α ⊕ B Height) → Bool) : Stacked nested (pending.filter p) :=
  ⟨stacked.descending.filter p, fun j b member => stacked.nested j b (List.mem_filter.mp member).1⟩

theorem stacked_place {j : ℕ} {rest : List (ℕ × (α ⊕ B Height))} (stacked : Stacked nested rest)
    (below : ∀ e ∈ rest, e.1 < j) (xs : List (α ⊕ B (Option Height)))
    (inside : ∀ b, .inr b ∈ xs → ∀ later, nested (j + later) (rename (heights.inSplit j) b))
    (i : ℕ) : Stacked nested (heights.place j i xs ++ rest) := by
  induction xs generalizing i with
  | nil => exact stacked
  | cons x xs ih =>
      refine stacked_cons.mpr ⟨fun e member => ?_, fun b shape => ?_,
        ih (fun b member => inside b (List.mem_cons_of_mem _ member)) (i + 1)⟩
      · rcases List.mem_append.mp member with member | member
        · obtain ⟨_, later, _, _, _, lt, rfl⟩ := mem_place member
          simp only [heights]
          omega
        · have := below e member
          simp only [heights]
          omega
      · cases x with
        | inl a => simp at shape
        | inr b' =>
            simp only [renameItem_inr, Sum.inr.injEq] at shape
            subst shape
            exact inside b' (List.mem_cons_self ..) xs.length

/-- **Under heights no names are ever confused**, if the scopes of the language are nested. -/
theorem heights_keep {rules : List α → Rules B α ε}
    (nesting : ∀ found, Nesting (rules found) nested) :
    heights.Keeps rules fun c => Stacked nested c.pending where
  step := by
    rintro ⟨found, _ | ⟨⟨j, a | b⟩, rest⟩, raised⟩ stacked
    · exact stacked
    · exact (stacked_cons.mp stacked).2.2
    · obtain ⟨below, inside, others⟩ := stacked_cons.mp stacked
      have kept := (nesting found).move (inside b rfl)
      simp only [step]
      cases move : rules found _ b with
      | answer a => exact others
      | raise e => exact ⟨List.Pairwise.nil, by simp [Naming.act]⟩
      | next b' =>
          rw [move] at kept
          refine stacked_cons.mpr ⟨below, ?_, others⟩
          rintro _ ⟨rfl⟩
          exact kept
      | split xs =>
          rw [move] at kept
          exact stacked_place others below xs kept 0
      | fork b₁ b₂ =>
          rw [move] at kept
          obtain ⟨first, second⟩ := kept
          refine stacked_cons.mpr ⟨fun e member => ?_, ?_, stacked_cons.mpr ⟨below, ?_, others⟩⟩
          · rcases List.mem_cons.mp member with rfl | member
            · simp [heights]
            · have := below e member
              simp only [heights]
              omega
          · rintro _ ⟨rfl⟩
            exact first
          · rintro _ ⟨rfl⟩
            exact second
      | commit s b' =>
          rw [move] at kept
          refine stacked_cons.mpr ⟨fun e member => ?_, ?_, others.filter _⟩
          · obtain ⟨member, outside⟩ := List.mem_filter.mp member
            have := below e member
            cases s with
            | upFrom x =>
                simp only [heights, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
                  not_le] at outside
                simp only [heights]
                omega
            | only x =>
                simp only [heights, Bool.not_eq_eq_eq_not, Bool.not_true,
                  decide_eq_false_iff_not] at outside
                simp only [heights]
                split <;> omega
          · rintro _ ⟨rfl⟩
            exact kept
  fits := by
    rintro ⟨found, pending, raised⟩ stacked j b rest shape
    dsimp only at shape stacked ⊢
    subst shape
    obtain ⟨below, inside, _⟩ := stacked_cons.mp stacked
    replace inside := inside b rfl
    have under : ∀ u ∈ rest.map Prod.fst, u < j := by
      intro u member
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      exact below e inside
    refine ⟨fun u member => ?_, fun u member => ?_, fun u member => ?_,
      fun s mentioned i later => ?_, fun s b' move s' mentioned => ?_⟩
    · have := under u member
      simp only [heights, decide_eq_false_iff_not]
      omega
    · have := under u member
      simp only [heights, decide_eq_false_iff_not]
      omega
    · have := under u member
      simp only [heights, decide_eq_false_iff_not]
      omega
    · have bounded := (nesting found).below inside s mentioned
      cases s <;> simp only [Height.Below] at bounded <;>
        simp only [heights, decide_eq_decide] <;> omega
    · have kept := (nesting found).move inside
      rw [move] at kept
      have bounded := (nesting found).below kept s' mentioned
      have less := kept_le j s
      generalize heights.kept j s = j' at bounded less ⊢
      cases s' <;> simp only [Height.Below] at bounded <;>
        simp only [heights, decide_eq_decide] <;> omega

end Heights

/-! ### The stack itself -/

/-- **A stack of waiting branches**, the next one first. A place is *dead*, `none`, when the branch
that waited there is forgotten while branches above it stay: these know their scopes by height, so
the place has to stay too. -/
structure Stack (α β ε : Type) where
  found : List α
  places : List (Option (α ⊕ β))
  raised : Option ε

/-- Leave the place at height `x` dead. -/
def vacate {X : Type} (x : ℕ) : List (Option X) → List (Option X)
  | [] => []
  | p :: below => if below.length = x then none :: below else p :: vacate x below

/-- Forget what waits in a scope. A segment that reaches to the top is cut off, and so is a single
place at the top; a place in the middle is left dead. -/
def Height.release {X : Type} : Height → List (Option X) → List (Option X)
  | .upFrom x, places => Machines.ScopedCommit.retainBottom x places
  | .only x, places => if places.length = x + 1 then places.tail else vacate x places

/-- The branches that wait in a stack, each with the number of places below it. -/
def tagged {X : Type} : List (Option X) → List (ℕ × X)
  | [] => []
  | none :: below => tagged below
  | some x :: below => (below.length, x) :: tagged below

section Places

variable {X : Type}

theorem tagged_lt (places : List (Option X)) : ∀ e ∈ tagged places, e.1 < places.length := by
  induction places with
  | nil => simp [tagged]
  | cons p below ih =>
      intro e member
      cases p with
      | none => exact Nat.lt_succ_of_lt (ih e member)
      | some x =>
          rcases List.mem_cons.mp member with rfl | member
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (ih e member)

theorem length_vacate (x : ℕ) (places : List (Option X)) :
    (vacate x places).length = places.length := by
  induction places with
  | nil => rfl
  | cons p below ih =>
      simp only [vacate]
      split <;> simp [ih]

theorem retainBottom_cons (x : ℕ) (p : Option X) (below : List (Option X)) :
    Machines.ScopedCommit.retainBottom x (p :: below) =
      if x ≤ below.length then Machines.ScopedCommit.retainBottom x below else p :: below := by
  unfold Machines.ScopedCommit.retainBottom
  split
  · next under =>
      have shape : (p :: below).length - x = (below.length - x) + 1 := by
        simp only [List.length_cons]
        omega
      rw [shape, List.drop_succ_cons]
  · next above =>
      have shape : (p :: below).length - x = 0 := by
        simp only [List.length_cons]
        omega
      rw [shape, List.drop_zero]

theorem length_release (s : Height) (places : List (Option X)) :
    (s.release places).length = heights.kept places.length s := by
  cases s with
  | upFrom x =>
      simp only [Height.release, Machines.ScopedCommit.retainBottom, List.length_drop, heights]
      omega
  | only x =>
      simp only [Height.release, heights]
      split
      · next top => rw [List.length_tail, top, Nat.add_sub_cancel]
      · exact length_vacate x places

/-- What waits at one height, forgotten where it is on top, -/
theorem tagged_top (p : Option X) (below : List (Option X)) :
    tagged below =
      (tagged (p :: below)).filter fun e => !heights.covers (.only below.length) e.1 := by
  have keep : ∀ e ∈ tagged below, (!heights.covers (.only below.length) e.1) = true := by
    intro e member
    have := tagged_lt below e member
    simp only [heights, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    omega
  cases p with
  | none => exact (List.filter_eq_self.mpr keep).symm
  | some y =>
      simp only [tagged, List.filter_cons, heights, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false]
      exact (List.filter_eq_self.mpr keep).symm

/-- and in the middle. -/
theorem tagged_vacate (x : ℕ) (places : List (Option X)) :
    tagged (vacate x places) = (tagged places).filter fun e => !heights.covers (.only x) e.1 := by
  induction places with
  | nil => rfl
  | cons p below ih =>
      rw [vacate]
      split
      · next here =>
          subst here
          exact tagged_top p below
      · next elsewhere =>
          cases p with
          | none => exact ih
          | some y =>
              have other : ¬ x = below.length := fun same => elsewhere same.symm
              simp [tagged, length_vacate, ih, heights, other]

/-- Forgetting a scope in the stack forgets the branches that the scope covers, and no others. -/
theorem tagged_release (s : Height) (places : List (Option X)) :
    tagged (s.release places) = (tagged places).filter fun e => !heights.covers s e.1 := by
  cases s with
  | only x =>
      simp only [Height.release]
      split
      · next top =>
          cases places with
          | nil => simp at top
          | cons p below =>
              obtain rfl : below.length = x := by simpa using top
              exact tagged_top p below
      · exact tagged_vacate x places
  | upFrom x =>
      induction places with
      | nil => simp [Height.release, Machines.ScopedCommit.retainBottom, tagged]
      | cons p below ih =>
          simp only [Height.release] at ih ⊢
          rw [retainBottom_cons]
          split
          · next under =>
              rw [ih]
              cases p with
              | none => rfl
              | some y => simp [tagged, heights, under]
          · next above =>
              have keep : ∀ e ∈ tagged below, (!heights.covers (.upFrom x) e.1) = true := by
                intro e member
                have := tagged_lt below e member
                simp only [heights, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
                omega
              cases p with
              | none => exact (List.filter_eq_self.mpr keep).symm
              | some y =>
                  refine (List.filter_eq_self.mpr fun e member => ?_).symm
                  rcases List.mem_cons.mp member with rfl | member
                  · simpa [heights] using above
                  · exact keep e member

/-- The number of dead places. -/
def dead (places : List (Option X)) : ℕ := places.countP Option.isNone

theorem dead_vacate_le (x : ℕ) (places : List (Option X)) :
    dead (vacate x places) ≤ dead places + 1 := by
  induction places with
  | nil => simp [vacate, dead]
  | cons p below ih =>
      simp only [dead] at ih
      rw [vacate]
      split
      · simp only [dead, List.countP_cons, Option.isNone_none, ite_true]
        omega
      · simp only [dead, List.countP_cons]
        omega

/-- A commitment leaves at most one more place dead. -/
theorem dead_release_le (s : Height) (places : List (Option X)) :
    dead (s.release places) ≤ dead places + 1 := by
  cases s with
  | upFrom x =>
      exact Nat.le_succ_of_le ((List.drop_sublist _ _).countP_le)
  | only x =>
      simp only [Height.release]
      split
      · exact Nat.le_succ_of_le ((List.tail_sublist _).countP_le)
      · exact dead_vacate_le x places

end Places

section StackStep

variable {B : Type → Type} [Scoped B] {α ε : Type}

/-- **One step of the stack.** A dead place is taken away, and nothing else happens; an answer that
waits is recorded; a branch makes its move, where a new scope is named by the height at which it
begins. -/
def stackStep (rules : List α → Rules B α ε) (m : Stack α (B Height) ε) :
    Stack α (B Height) ε :=
  match m.places with
  | [] => m
  | none :: below => ⟨m.found, below, m.raised⟩
  | some (.inl a) :: below => ⟨m.found ++ [a], below, m.raised⟩
  | some (.inr b) :: below =>
      match rules m.found Height b with
      | .answer a => ⟨m.found ++ [a], below, m.raised⟩
      | .next b' => ⟨m.found, some (.inr b') :: below, m.raised⟩
      | .split xs =>
          ⟨m.found, (xs.map fun x => some (renameItem (heights.inSplit below.length) x)) ++ below,
            m.raised⟩
      | .fork b₁ b₂ =>
          ⟨m.found, some (.inr (rename (heights.inFork below.length) b₁)) :: some (.inr b₂) ::
            below, m.raised⟩
      | .commit s b' => ⟨m.found, some (.inr b') :: s.release below, m.raised⟩
      | .raise e => ⟨m.found, [], some e⟩

/-- The search that a stack is. -/
def Stack.search (m : Stack α (B Height) ε) : Progress ℕ α (B Height) ε :=
  ⟨m.found, tagged m.places, m.raised⟩

/-- Does the next step only take a dead place away? -/
def Stack.idle {α β ε : Type} (m : Stack α β ε) : Bool :=
  match m.places with
  | none :: _ => true
  | _ => false

theorem tagged_split (below : List (Option (α ⊕ B Height))) (xs : List (α ⊕ B (Option Height)))
    (i : ℕ) :
    tagged ((xs.map fun x => some (renameItem (heights.inSplit below.length) x)) ++ below) =
      heights.place below.length i xs ++ tagged below := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      have here : ((xs.map fun x => some (renameItem (heights.inSplit below.length) x)) ++
          below).length = heights.child below.length i xs.length := by
        simp [heights, Nat.add_comm]
      simp only [List.map_cons, List.cons_append, tagged, Naming.place, ih (i + 1), here]

/-- **The stack is the search under heights.** Its steps are the steps of the search, but for those
that take a dead place away. -/
theorem search_stackStep (rules : List α → Rules B α ε) (m : Stack α (B Height) ε) :
    (stackStep rules m).search = if m.idle then m.search else step heights rules m.search := by
  rcases m with ⟨found, _ | ⟨_ | a | b, below⟩, raised⟩
  · rfl
  · rfl
  · rfl
  · simp only [stackStep, Stack.search, Stack.idle, Bool.false_eq_true, ite_false, step, tagged]
    cases move : rules found Height b with
    | answer a => rfl
    | next b' => rfl
    | raise e => rfl
    | split xs => simp only [Naming.act, tagged_split below xs 0]
    | fork b₁ b₂ => rfl
    | commit s b' => simp only [Naming.act, tagged, tagged_release, length_release]

/-- A step leaves at most one more place dead. -/
theorem dead_stackStep_le (rules : List α → Rules B α ε) (m : Stack α (B Height) ε) :
    dead (stackStep rules m).places ≤ dead m.places + 1 := by
  rcases m with ⟨found, _ | ⟨_ | a | b, below⟩, raised⟩
  · exact Nat.le_succ _
  · simp only [stackStep, dead, List.countP_cons, Option.isNone_none, ite_true]
    omega
  · simp only [stackStep, dead, List.countP_cons]
    omega
  · simp only [stackStep]
    cases rules found Height b with
    | answer a =>
        simp only [dead, List.countP_cons]
        omega
    | next b' => simp [dead]
    | raise e => simp [dead]
    | split xs =>
        have none : (xs.map fun x => some (renameItem (heights.inSplit below.length) x)).countP
            Option.isNone = 0 := by
          simp [List.countP_eq_zero]
        simp only [dead, List.countP_append, none, List.countP_cons]
        omega
    | fork b₁ b₂ => simp [dead]
    | commit s b' =>
        have := dead_release_le s below
        simp only [dead, List.countP_cons, Option.isNone_some, Bool.false_eq_true, ite_false,
          Nat.add_zero] at this ⊢
        exact this

/-- A first branch that only goes on leaves the rest of the stack as it is. -/
theorem stackStep_next {rules : List α → Rules B α ε} {found : List α} {b b' : B Height}
    {below : List (Option (α ⊕ B Height))} {raised : Option ε}
    (move : rules found Height b = .next b') :
    stackStep rules ⟨found, some (.inr b) :: below, raised⟩ =
      ⟨found, some (.inr b') :: below, raised⟩ := by
  simp only [stackStep, move]

end StackStep

/-! ### Branches whose scopes have no names

What a branch does when nobody has names for its scopes, it does on the stack. So a machine without
commitments, which has no scopes, can be compared with one that has them. -/

section Unnamed

variable {B : Type → Type} [Scoped B] {α ε : Type} {rules : List α → Rules B α ε} {found : List α}
  {b : B Height} {below : List (Option (α ⊕ B Height))} {raised : Option ε}

/-- A branch that ends with an answer whatever its scopes are. -/
theorem stackStep_answer (natural : (rules found).Natural) {a : α}
    (move : rules found Unit (rename (fun _ => ()) b) = .answer a) :
    stackStep rules ⟨found, some (.inr b) :: below, raised⟩ = ⟨found ++ [a], below, raised⟩ := by
  rw [natural] at move
  cases here : rules found Height b with
  | answer a' =>
      rw [here] at move
      cases move
      simp only [stackStep, here]
  | _ => rw [here] at move; cases move

/-- A branch that goes on whatever its scopes are. -/
theorem stackStep_goes (natural : (rules found).Natural) {b' : B Unit}
    (move : rules found Unit (rename (fun _ => ()) b) = .next b') :
    ∃ b₀, rename (fun _ => ()) b₀ = b' ∧
      stackStep rules ⟨found, some (.inr b) :: below, raised⟩ =
        ⟨found, some (.inr b₀) :: below, raised⟩ := by
  rw [natural] at move
  cases here : rules found Height b with
  | next b₀ =>
      rw [here] at move
      cases move
      exact ⟨b₀, rfl, by simp only [stackStep, here]⟩
  | _ => rw [here] at move; cases move

/-- A branch that splits whatever its scopes are. -/
theorem stackStep_splits (natural : (rules found).Natural) {xs : List (α ⊕ B (Option Unit))}
    (move : rules found Unit (rename (fun _ => ()) b) = .split xs) :
    ∃ places, (stackStep rules ⟨found, some (.inr b) :: below, raised⟩) =
        ⟨found, places ++ below, raised⟩ ∧
      places.map (Option.map (renameItem fun _ => ())) =
        xs.map fun x => some (renameItem (fun _ => ()) x) := by
  rw [natural] at move
  cases here : rules found Height b with
  | split ys =>
      rw [here] at move
      cases move
      refine ⟨ys.map fun x => some (renameItem (heights.inSplit below.length) x),
        by simp only [stackStep, here], ?_⟩
      simp only [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, Option.map_some, renameItem_renameItem, Function.comp_def]
  | _ => rw [here] at move; cases move

/-- The branches of a split, read as branches of another search. -/
theorem place_map {B' : Type → Type} [Scoped B'] {α' T S : Type} (N : Naming T S)
    (t : T) (f : α ⊕ B (Option S) → α' ⊕ B' (Option S)) (g : α ⊕ B S → α' ⊕ B' S)
    (same : ∀ x, g (renameItem (N.inSplit t) x) = renameItem (N.inSplit t) (f x))
    (xs : List (α ⊕ B (Option S))) (i : ℕ) :
    (N.place t i xs).map (fun e => (e.1, g e.2)) = N.place t i (xs.map f) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp only [Naming.place, List.map_cons, ih, same, List.length_map]

end Unnamed

/-! ### The search only goes on -/

section Laws

variable {B : Type → Type} [Scoped B] {α ε T S : Type}

/-- A search in which no branch waits stays as it is. -/
theorem step_ended (N : Naming T S) (rules : List α → Rules B α ε) {c : Progress T α (B S) ε}
    (ended : c.pending = []) : step N rules c = c := by
  rcases c with ⟨found, pending, raised⟩
  dsimp only at ended
  subst ended
  rfl

/-- A step only adds answers. -/
theorem step_grows (N : Naming T S) (rules : List α → Rules B α ε) (c : Progress T α (B S) ε) :
    c.found <+: (step N rules c).found := by
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩
  · exact List.prefix_refl _
  · exact List.prefix_append _ _
  · simp only [step]
    cases rules found S b <;>
      first | exact List.prefix_refl _ | exact List.prefix_append _ _

theorem steps_grow (N : Naming T S) (rules : List α → Rules B α ε) (c : Progress T α (B S) ε)
    (n : ℕ) : c.found <+: ((step N rules)^[n] c).found := by
  induction n generalizing c with
  | zero => exact List.prefix_refl _
  | succ n ih => exact (step_grows N rules c).trans (ih (step N rules c))

/-- A branch may go on at a node below its own: the view stays the same. -/
theorem view_deeper {w v : List ℕ} {b : B (List ℕ)} {rest : List (List ℕ × (α ⊕ B (List ℕ)))}
    {found : List α} {raised : Option ε} (above : ∀ s, Mentions b s → w <+: s → s = w) :
    addresses.view ⟨found, (w ++ v, .inr b) :: rest, raised⟩ =
      addresses.view ⟨found, (w, .inr b) :: rest, raised⟩ := by
  have same : rename (addresses.cover (w ++ v) (rest.map Prod.fst)) b =
      rename (addresses.cover w (rest.map Prod.fst)) b := by
    refine rename_congr fun s mentioned => ?_
    simp only [Naming.cover, addresses, Prod.mk.injEq, and_true, decide_eq_decide]
    constructor
    · intro inside
      rcases List.prefix_or_prefix_of_prefix inside (List.prefix_append w v) with before | after
      · exact before
      · rw [above s mentioned after]
    · exact fun inside => inside.trans (List.prefix_append w v)
  simp only [Naming.view, Naming.viewPending, renameItem_inr, same]

/-- A step without names only adds answers. -/
theorem viewStep_grows (rules : List α → Rules B α ε) (v : Seen B α ε) :
    v.found <+: (viewStep rules v).found := by
  rcases v with ⟨found, _ | ⟨a | b, rest⟩, raised⟩
  · exact List.prefix_refl _
  · exact List.prefix_append _ _
  · simp only [viewStep]
    cases rules found Cover b <;>
      first | exact List.prefix_refl _ | exact List.prefix_append _ _

/-- A search in which no branch waits stays as it is. -/
theorem viewStep_ended (rules : List α → Rules B α ε) {v : Seen B α ε} (ended : v.waiting = []) :
    viewStep rules v = v := by
  rcases v with ⟨found, waiting, raised⟩
  dsimp only at ended
  subst ended
  rfl

/-- An error leaves no branch. -/
theorem viewStep_raised (rules : List α → Rules B α ε) {v : Seen B α ε}
    (stopped : v.raised ≠ none → v.waiting = []) :
    (viewStep rules v).raised ≠ none → (viewStep rules v).waiting = [] := by
  rcases v with ⟨found, _ | ⟨a | b, rest⟩, raised⟩
  · exact stopped
  · intro error
    simpa using stopped error
  · simp only [viewStep]
    cases rules found Cover b with
    | raise e => exact fun _ => rfl
    | _ =>
        intro error
        simpa using stopped error

end Laws

/-! ### From heights to addresses -/

/-- The node that a height names, when the stack is laid along the tree: the branch at height `j`
waits at the end of the first edge of the node `1 ⋯ 1` (`j` times), and what is above it lies below
the second edge. -/
def Height.address : Height → List ℕ
  | .upFrom x => List.replicate x 1
  | .only x => List.replicate x 1 ++ [0]

/-- **Give addresses to a search under heights.** -/
def Progress.readdress {B : Type → Type} [Scoped B] {α ε : Type}
    (c : Progress ℕ α (B Height) ε) : Progress (List ℕ) α (B (List ℕ)) ε :=
  ⟨c.found,
    c.pending.map fun e => (List.replicate e.1 1 ++ [0], renameItem Height.address e.2), c.raised⟩

theorem replicate_prefix : ∀ x j : ℕ,
    List.replicate x 1 <+: List.replicate j 1 ++ [0] ↔ x ≤ j
  | 0, j => by simp
  | x + 1, 0 => by simp [List.replicate_succ]
  | x + 1, j + 1 => by
      simp [List.replicate_succ, List.cons_prefix_cons, replicate_prefix x j]

theorem replicate_zero_prefix : ∀ x j : ℕ,
    List.replicate x 1 ++ [0] <+: List.replicate j 1 ++ [0] ↔ x = j
  | 0, 0 => by simp
  | 0, j + 1 => by simp [List.replicate_succ]
  | x + 1, 0 => by simp [List.replicate_succ]
  | x + 1, j + 1 => by
      simp [List.replicate_succ, List.cons_prefix_cons, replicate_zero_prefix x j]

/-- An address covers exactly what its height covered. -/
theorem covers_address (s : Height) (j : ℕ) :
    addresses.covers s.address (List.replicate j 1 ++ [0]) = heights.covers s j := by
  cases s with
  | upFrom x => simp only [addresses, Height.address, heights, replicate_prefix]
  | only x => simp only [addresses, Height.address, heights, replicate_zero_prefix]

/-- Other names with the same covers give the same view. -/
theorem view_retag {B : Type → Type} [Scoped B] {α T S T' S' : Type} {N : Naming T S}
    {N' : Naming T' S'} (f : T → T') (g : S → S')
    (same : ∀ s t, N'.covers (g s) (f t) = N.covers s t) (l : List (T × (α ⊕ B S))) :
    N'.viewPending (l.map fun e => (f e.1, renameItem g e.2)) = N.viewPending l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [List.map_cons, Naming.viewPending, ih, renameItem_renameItem]
      congr 1
      refine congrArg (fun h => renameItem h e.2) (funext fun s => ?_)
      simp only [Function.comp_apply, Naming.cover, same, List.map_map, Function.comp_def]

theorem view_readdress {B : Type → Type} [Scoped B] {α ε : Type}
    (c : Progress ℕ α (B Height) ε) : addresses.view c.readdress = heights.view c := by
  simp only [Naming.view, Progress.readdress,
    view_retag (N := heights) (N' := addresses) (fun j => List.replicate j 1 ++ [0]) Height.address
      covers_address]

theorem apart_readdress {B : Type → Type} [Scoped B] {α ε : Type} {nested : ℕ → B Height → Prop}
    (below : ∀ {j b}, nested j b → ∀ s, Mentions b s → s.Below j)
    {c : Progress ℕ α (B Height) ε} (stacked : Stacked nested c.pending) :
    Apart c.readdress.pending := by
  refine ⟨?_, fun w b member => ?_⟩
  · simp only [Progress.readdress, List.pairwise_map]
    refine stacked.descending.imp fun lower inside => ?_
    exact absurd ((replicate_zero_prefix _ _).mp inside) (by omega)
  · obtain ⟨⟨j, x⟩, waits, same⟩ := List.mem_map.mp member
    obtain ⟨rfl, shape⟩ := Prod.mk.inj same
    cases x with
    | inl a => simp at shape
    | inr b₀ =>
        simp only [renameItem_inr, Sum.inr.injEq] at shape
        subst shape
        intro s mentioned inside
        obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
        have bounded := below (stacked.nested j b₀ waits) s named
        exfalso
        cases s with
        | upFrom x =>
            have := inside.length_le
            simp only [Height.Below] at bounded
            simp only [Height.address, List.length_append, List.length_replicate,
              List.length_singleton] at this
            omega
        | only x =>
            have := (replicate_zero_prefix _ _).mp inside
            simp only [Height.Below] at bounded
            omega

/-! ## Reading one search as another -/

/-- **A reading** of the states of one search as states of another, which passes the scopes on. -/
structure Reading (B B' : Type → Type) [Scoped B] [Scoped B'] where
  read : {S : Type} → B S → B' S
  rename_read : ∀ {S T : Type} (f : S → T) (b : B S), rename f (read b) = read (rename f b)

section Read

variable {B B' : Type → Type} [Scoped B] [Scoped B'] {α α' ε T S S' : Type} (r : Reading B B')
  (f : α → α')

/-- A state mentions what its reading mentions. -/
theorem Reading.mentions {b : B S} {s : S} (mentioned : Mentions (r.read b) s) : Mentions b s := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  rw [← same, ← r.rename_read] at mentioned
  obtain ⟨u, _, rfl⟩ := Scoped.mentions_rename mentioned
  exact u.2

/-- Reading a state that may wait as an answer. -/
def Reading.item : α ⊕ B S → α' ⊕ B' S := Sum.map f r.read

@[simp] theorem Reading.item_inl (a : α) : r.item f (.inl a : α ⊕ B S) = .inl (f a) := rfl

@[simp] theorem Reading.item_inr (b : B S) : r.item f (.inr b) = .inr (r.read b) := rfl

theorem Reading.rename_item (g : S → S') (x : α ⊕ B S) :
    renameItem g (r.item f x) = r.item f (renameItem g x) := by
  cases x <;> simp [r.rename_read]

def Move.map : Move B α ε S → Move B' α' ε S
  | .answer a => .answer (f a)
  | .next b => .next (r.read b)
  | .split xs => .split (xs.map (r.item f))
  | .fork b₁ b₂ => .fork (r.read b₁) (r.read b₂)
  | .commit s b => .commit s (r.read b)
  | .raise e => .raise e

def Seen.map (v : Seen B α ε) : Seen B' α' ε := ⟨v.found.map f, v.waiting.map (r.item f), v.raised⟩

def Progress.map (c : Progress T α (B S) ε) : Progress T α' (B' S) ε :=
  ⟨c.found.map f, c.pending.map fun e => (e.1, r.item f e.2), c.raised⟩

theorem viewPending_map (N : Naming T S) (l : List (T × (α ⊕ B S))) :
    N.viewPending (l.map fun e => (e.1, r.item f e.2)) = (N.viewPending l).map (r.item f) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [List.map_cons, Naming.viewPending, ih, List.map_map, Function.comp_def,
        r.rename_item]

theorem view_map (N : Naming T S) (c : Progress T α (B S) ε) :
    N.view (c.map r f) = (N.view c).map r f := by
  simp only [Naming.view, Progress.map, Seen.map, viewPending_map]

theorem splitSeen_map (n : ℕ) (xs : List (α ⊕ B (Option Cover))) :
    splitSeen n (xs.map (r.item f)) = (splitSeen n xs).map (r.item f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, splitSeen, List.length_map, ih, r.rename_item]

theorem strikeWaiting_map (marks : List Bool) (xs : List (α ⊕ B Cover)) :
    strikeWaiting marks (xs.map (r.item f)) = (strikeWaiting marks xs).map (r.item f) := by
  induction marks generalizing xs with
  | nil => cases xs <;> rfl
  | cons mark marks ih =>
      cases xs with
      | nil => cases mark <;> rfl
      | cons x xs => cases mark <;> simp only [List.map_cons, strikeWaiting, ih, r.rename_item]

/-- The reading of what a move makes of the search is what the reading of the move makes of the
reading. -/
theorem act_map (found : List α) (raised : Option ε) (rest : List (α ⊕ B Cover))
    (move : Move B α ε Cover) :
    Seen.act (found.map f) raised (rest.map (r.item f)) (move.map r f) =
      (Seen.act found raised rest move).map r f := by
  cases move with
  | answer a => simp [Move.map, Seen.act, Seen.map]
  | next b' => simp [Move.map, Seen.act, Seen.map]
  | raise e => simp [Move.map, Seen.act, Seen.map]
  | split xs =>
      simp only [Move.map, Seen.act, Seen.map, List.length_map, splitSeen_map, List.map_append]
  | fork b₁ b₂ =>
      simp only [Move.map, Seen.act, Seen.map, List.length_map, List.map_cons, Reading.item_inr,
        r.rename_read]
  | commit s b' =>
      simp only [Move.map, Seen.act, Seen.map, strikeWaiting_map, List.map_cons,
        Reading.item_inr, r.rename_read]

/-- Addresses that are not confused stay so under a reading. -/
theorem Apart.read {pending : List (List ℕ × (α ⊕ B (List ℕ)))} (apart : Apart pending) :
    Apart (pending.map fun e => (e.1, r.item f e.2)) := by
  refine ⟨List.pairwise_map.mpr apart.disjoint, fun w b member s mentioned => ?_⟩
  obtain ⟨⟨w, x⟩, waits, same⟩ := List.mem_map.mp member
  obtain ⟨rfl, shape⟩ := Prod.mk.inj same
  cases x with
  | inl a => simp at shape
  | inr b' =>
      rw [← Sum.inr.inj shape] at mentioned
      exact apart.above w b' waits s (r.mentions mentioned)

end Read

/-! ## What the names of scopes do not touch -/

/-- A property of states holds of every state that a move goes on with. -/
def Move.All {B : Type → Type} {α ε S : Type} (P : ∀ {S : Type}, B S → Prop) :
    Move B α ε S → Prop
  | .answer _ => True
  | .next b => P b
  | .split xs => ∀ b, .inr b ∈ xs → P b
  | .fork b₁ b₂ => P b₁ ∧ P b₂
  | .commit _ b => P b
  | .raise _ => True

section Properties

variable {B : Type → Type} [Scoped B] {α ε : Type} {P : ∀ {S : Type}, B S → Prop}

theorem mem_vacate {X : Type} {x : X} {height : ℕ} {places : List (Option X)}
    (member : some x ∈ vacate height places) : some x ∈ places := by
  induction places with
  | nil => exact member
  | cons p below ih =>
      rw [vacate] at member
      split at member
      · rcases List.mem_cons.mp member with shape | member
        · cases shape
        · exact List.mem_cons_of_mem _ member
      · rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih member)

/-- A commitment puts nothing new in the stack. -/
theorem mem_release {X : Type} {x : X} {s : Height} {places : List (Option X)}
    (member : some x ∈ s.release places) : some x ∈ places := by
  cases s with
  | upFrom height => exact (List.drop_sublist _ _).subset member
  | only height =>
      simp only [Height.release] at member
      split at member
      · exact (List.tail_sublist _).subset member
      · exact mem_vacate member

/-- A stack in which no answer waits stays so, if no split has an answer among its branches. -/
theorem no_answer_waits {rules : List α → Rules B α ε} (m : Stack α (B Height) ε)
    (split : ∀ b xs, rules m.found Height b = .split xs → ∀ a, .inl a ∉ xs)
    (before : ∀ a, some (.inl a) ∉ m.places) : ∀ a, some (.inl a) ∉ (stackStep rules m).places := by
  rcases m with ⟨found, _ | ⟨_ | a | b, below⟩, raised⟩
  · exact before
  · exact fun a member => before a (List.mem_cons_of_mem _ member)
  · exact fun a member => before a (List.mem_cons_of_mem _ member)
  · have others : ∀ a, some (.inl a) ∉ below := fun a member =>
      before a (List.mem_cons_of_mem _ member)
    have none := split b
    dsimp only at none
    simp only [stackStep]
    cases shape : rules found Height b with
    | answer a => exact others
    | raise e => simp
    | next b' => simpa using others
    | split xs =>
        intro a member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨x, inside, same⟩ := List.mem_map.mp member
          cases x with
          | inl a' => exact none xs shape a' inside
          | inr b' => simp at same
        · exact others a member
    | fork b₁ b₂ => simpa using others
    | commit s b' =>
        intro a member
        rcases List.mem_cons.mp member with same | member
        · simp at same
        · exact others a (mem_release member)

/-- **A property that every move keeps, and that is blind to the names of scopes, is kept by every
step of a stack.** -/
theorem all_stackStep (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S), P (rename f b) ↔ P b)
    {rules : List α → Rules B α ε} (m : Stack α (B Height) ε)
    (move : ∀ b, P b → (rules m.found Height b).All P)
    (all : ∀ b, some (.inr b) ∈ m.places → P b) :
    ∀ b, some (.inr b) ∈ (stackStep rules m).places → P b := by
  rcases m with ⟨found, _ | ⟨_ | a | b, below⟩, raised⟩
  · exact all
  · exact fun b member => all b (List.mem_cons_of_mem _ member)
  · exact fun b member => all b (List.mem_cons_of_mem _ member)
  · have others : ∀ b, some (.inr b) ∈ below → P b := fun b member =>
      all b (List.mem_cons_of_mem _ member)
    have kept := move b (all b (List.mem_cons_self ..))
    dsimp only at kept
    simp only [stackStep]
    cases shape : rules found Height b with
    | answer a => exact others
    | raise e => simp
    | next b' =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj (Option.some.inj same) ▸ kept
        · exact others c member
    | split xs =>
        rw [shape] at kept
        intro c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨x, inside, same⟩ := List.mem_map.mp member
          cases x with
          | inl a => simp at same
          | inr b' =>
              rw [← Sum.inr.inj (Option.some.inj same)]
              exact (rename_iff _ _).mpr (kept b' inside)
        · exact others c member
    | fork b₁ b₂ =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj (Option.some.inj same) ▸ (rename_iff _ _).mpr kept.1
        · rcases List.mem_cons.mp member with same | member
          · exact Sum.inr.inj (Option.some.inj same) ▸ kept.2
          · exact others c member
    | commit s b' =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj (Option.some.inj same) ▸ kept
        · exact others c (mem_release member)

end Properties

/-! ## Laws of covers -/

theorem strike_replicate {X : Type} (n : ℕ) (xs : List X) :
    strike (List.replicate n false) xs = xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [List.replicate_succ, strike, ih]

theorem strikeWaiting_replicate {B : Type → Type} [Scoped B] {α : Type} (n : ℕ)
    (xs : List (α ⊕ B Cover)) : strikeWaiting (List.replicate n false) xs = xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          have same : Cover.strike (List.replicate n false) = id := by
            funext c
            simp [Cover.strike, strike_replicate]
          simp only [List.replicate_succ, strikeWaiting, ih, same]
          cases x <;> simp [renameItem, Scoped.rename_id]

/-- The only branch of a split sees its scopes as the state before it did. -/
theorem splitCover_only (n : ℕ) (c : Cover) : splitCover n 0 (some c) = c := by
  simp [splitCover]

/-- **A split into one branch, which names nothing new, is the branch going on.** -/
theorem act_split_one {B : Type → Type} [Scoped B] {α ε : Type} (found : List α)
    (raised : Option ε) (rest : List (α ⊕ B Cover)) (b : B Cover) :
    Seen.act found raised rest (.split [.inr (rename some b)]) =
      Seen.act found raised rest (.next b) := by
  have same : rename (splitCover rest.length 0) (rename some b) = b := by
    rw [Scoped.rename_rename]
    exact rename_eq_self fun c _ => splitCover_only _ c
  simp [Seen.act, splitSeen, same]

/-- **A fork whose first branch has committed to the whole of it leaves no trace** in what the
branch sees of its older scopes. -/
theorem strike_forkCover (n : ℕ) (c : Cover) :
    Cover.strike (true :: List.replicate n false) (forkCover n (.outer c)) = c := by
  simp [Cover.strike, forkCover, strike, strike_replicate]

/-- And it leaves no trace in what waits. -/
theorem strikeWaiting_fork {B : Type → Type} [Scoped B] {α : Type} (n : ℕ) (x : α ⊕ B Cover)
    (rest : List (α ⊕ B Cover)) :
    strikeWaiting (true :: List.replicate n false) (x :: rest) = rest := by
  simp [strikeWaiting, strikeWaiting_replicate]

/-! ## Search without commitment -/

/-- States that mention no scope. -/
def Plain (σ : Type) (_ : Type) : Type := σ

instance (σ : Type) : Scoped (Plain σ) where
  rename _ b := b
  Mentions _ _ := False
  rename_id _ := rfl
  rename_rename _ _ _ := rfl
  mentions_rename h := h.elim
  restrict b _ _ := ⟨b, rfl⟩

section Spaces

variable {σ α ε S : Type}

/-- A search space, as rules that only split. -/
def ofSpace (space : Space σ α) : Rules (Plain σ) α ε :=
  fun S (s : σ) => .split (space.unfold s : List (α ⊕ Plain σ (Option S)))

/-- A configuration of the tree's search, as a search in progress. -/
def ofConfig (c : Config σ α) : Progress (List ℕ) α (Plain σ S) ε :=
  ⟨c.found.map Prod.snd, c.pending, none⟩

theorem place_addresses (w : List ℕ) (xs : List (α ⊕ Plain σ (Option (List ℕ)))) (i : ℕ) :
    addresses.place (B := Plain σ) w i xs =
      (List.finRange xs.length).map fun k => (w ++ [i + k.val], (xs[k] : α ⊕ σ)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [Naming.place, ih (i + 1), List.length_cons, List.finRange_succ, List.map_cons,
        List.map_map]
      refine congrArg₂ _ ?_ (List.map_congr_left fun k _ => ?_)
      · cases x <;> rfl
      · have shift : i + 1 + k.val = i + (k.succ : Fin (xs.length + 1)).val := by
          simp [Nat.add_comm, Nat.add_left_comm]
        simp only [Function.comp_apply, shift]
        rfl

/-- **Without commitments, the search under tree addresses is the tree's depth-first search**, step
for step. -/
theorem step_ofSpace (space : Space σ α) (c : Config σ α) :
    step addresses (fun _ => ofSpace space) (ofConfig c : Progress (List ℕ) α _ ε) =
      ofConfig (space.step Policy.dfs c) := by
  rcases c with ⟨found, _ | ⟨⟨w, a | s⟩, rest⟩⟩
  · rfl
  · simp [step, ofConfig, Space.step]
  · have place := place_addresses w (space.unfold s : List (α ⊕ Plain σ (Option (List ℕ)))) 0
    simp only [Nat.zero_add] at place
    exact congrArg (fun l : List (List ℕ × (α ⊕ Plain σ (List ℕ))) =>
      (⟨found.map Prod.snd, l.append rest, none⟩ : Progress (List ℕ) α (Plain σ (List ℕ)) ε)) place

end Spaces

/-! ## Axioms -/

#print axioms rename_congr
#print axioms view_step
#print axioms view_steps
#print axioms addresses_lawful
#print axioms addresses_keep
#print axioms heights_lawful
#print axioms heights_keep
#print axioms search_stackStep
#print axioms dead_stackStep_le
#print axioms view_readdress
#print axioms apart_readdress
#print axioms view_map
#print axioms act_map
#print axioms all_stackStep
#print axioms step_ofSpace

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
