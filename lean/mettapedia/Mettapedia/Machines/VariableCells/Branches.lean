module

public import Mettapedia.Machines.ObservedUndoLog
public import Mettapedia.Logic.Relation.BoundedReachability
public import Mettapedia.GSLT.Core.BindingStoreCapabilityAlgebra

/-!
# Branches that keep their variables in cells

A search has branches. A branch makes variables, binds them, leaves alternatives and goes back to
them, and it hands terms to others. This file says what that means, and how a machine does it.

* **What it means** (`Separate`): every branch has an environment of its own (`Env`), and so has every
  alternative that it has left. Whoever gets a term gets the part of the environment that the term
  reaches (`Env.part`), and is a branch from then on.
* **How the machine does it** (`Branch`): each variable of a branch has a cell that is changed in place,
  and going back undoes the changes with a log. A term that goes out takes the variables that it
  reaches with it, into a store of versions that anybody can read (`Versions`). Their cells then say
  that they have moved (`Cell.moved`).

Variables, terms and what terms hold besides variables are arbitrary: a function gives the variables
that occur in a term. A variable belongs to a branch: the variable `x` of one branch and the variable `x`
of another can have different values. Operations are data (`Op`), and a run is a list of them, each with the number of
the branch that does it (`run`). An operation that makes no sense, such as binding a variable that the
branch does not have, is refused: it changes nothing, and in both machines it is the same.

The log is the one of `MarkedUndoLog`: a record holds a cell with what stood in it before. It is
written only if the variable is older than the newest alternative (`Branch.write`).

## References

* D. H. D. Warren, *An abstract Prolog instruction set*, Technical Note 309, SRI International, 1983:
  cells, and a trail for the bindings of variables that are older than the newest choice point.
* D. Doligez and X. Leroy, *A concurrent, generational garbage collector for a multithreaded
  implementation of ML*, POPL 1993, 113–123: each thread has a heap of its own, and the common heap
  never points into one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)
open Mettapedia.GSLT.Core.BindingStoreCapabilityAlgebra (BindingStore)

universe u v w

/-! ## Environments -/

/-- The environment of a branch: the variables that it has, the newest first, and the terms to which
they are bound. The age of a variable is its place in this list. -/
structure Env (X : Type u) (T : Type v) where
  known : List X := []
  value : X → Option T := fun _ => none

section Reached

variable {X : Type u} {T : Type v} [DecidableEq X] (vars : T → List X) (look : X → Option (Option T))

/-- The variables that the value of `x` mentions, if `x` is bound. `look` is what a branch gets when it
asks for a variable. -/
def onward (x : X) : Finset X := ((look x).join.elim [] vars).toFinset

/-- **What `t` reaches**, found by a walk in rounds: its own variables, those that their values mention,
and so on. The walk ends with the first round that finds nothing new. One round for every variable that
there is suffices, and then it finds exactly what the bindings lead to (`mem_reached`). -/
def reached (rounds : ℕ) (t : T) : Finset X :=
  Mettapedia.Logic.Relation.saturate (onward vars look) rounds (vars t).toFinset

end Reached

namespace Env

variable {X : Type u} {T : Type v} [DecidableEq X]

/-- What a question for `x` gets: `none` if the branch has no such variable, `some none` if it is
free, `some (some t)` if it is bound to `t`. -/
def look (e : Env X T) (x : X) : Option (Option T) := if x ∈ e.known then some (e.value x) else none

/-- A new variable. It is free. -/
def make (e : Env X T) (x : X) : Env X T := ⟨x :: e.known, Function.update e.value x none⟩

/-- `x` gets the value `t`, whatever it was before. -/
def bind (e : Env X T) (x : X) (t : T) : Env X T := ⟨e.known, Function.update e.value x (some t)⟩

/-- The part of the environment that `t` reaches. This is what somebody has who gets `t`: exactly the
variables to which the bindings lead from `t` (`mem_part_iff`), with their values. -/
def part (vars : T → List X) (e : Env X T) (t : T) : Env X T :=
  ⟨e.known.filter (· ∈ reached vars e.look e.known.length t), e.value⟩

end Env

/-! ## Operations -/

/-- What a branch can do. -/
inductive Op (X : Type u) (T : Type v) where
  /-- Make a variable. -/
  | make (x : X)
  /-- Bind `x` to `t`. A variable that is bound already gets another value. -/
  | bind (x : X) (t : T)
  /-- Ask for the value of `x`. -/
  | read (x : X)
  /-- Leave an alternative: whoever goes back to it finds everything as it is now. -/
  | leave
  /-- Go back to the newest alternative. It is used up by this. -/
  | back
  /-- Discard the newest `n` alternatives. -/
  | cut (n : ℕ)
  /-- Hand out `t` itself, with its variables. Whoever gets it is a new branch. -/
  | escape (t : T)
  /-- Hand out a copy of `t` and of what it reaches. Whoever gets it is a new branch. The copies have the
  names of the variables of which they are copies: names of different branches have nothing to do with each
  other. If the term comes back to the branch, it matters whether the names were kept
  (`Constructs`, `takeIn`). -/
  | copy (t : T)
  /-- Take alternative `n`, counted from the newest, off the stack. It goes on as a new branch. -/
  | detach (n : ℕ)
  /-- Drop the records of the log that are of no use any more. -/
  | tidy
  deriving DecidableEq

section Runs

variable {X : Type u} {T : Type v} {B : Type w}

/-- One operation of the branch with number `o.1`. The branches that it makes get the next numbers. -/
def act (step : B → Op X T → B × List B) (bs : List B) (o : ℕ × Op X T) : List B :=
  match bs[o.1]? with
  | none => bs
  | some b => bs.set o.1 (step b o.2).1 ++ (step b o.2).2

/-- A run: any branch may have its turn at any time. -/
def run (step : B → Op X T → B × List B) (bs : List B) (ops : List (ℕ × Op X T)) : List B :=
  ops.foldl (act step) bs

/-- What branch `i` gets when it asks for `x`. -/
def ask (look : B → X → Option (Option T)) (bs : List B) (i : ℕ) (x : X) : Option (Option T) :=
  bs[i]?.bind (look · x)

/-- What the reads of a run get, in their order: all that the programs learn about their variables. -/
def answers (step : B → Op X T → B × List B) (look : B → X → Option (Option T)) :
    List B → List (ℕ × Op X T) → List (Option (Option T))
  | _, [] => []
  | bs, (i, .read x) :: rest => ask look bs i x :: answers step look (act step bs (i, .read x)) rest
  | bs, o :: rest => answers step look (act step bs o) rest

end Runs

/-! ## What the operations mean: every branch has an environment of its own -/

/-- A branch as it is meant: its environment, and one environment for each alternative that it has
left, the newest first. -/
structure Separate (X : Type u) (T : Type v) where
  now : Env X T := {}
  left : List (Env X T) := []

namespace Separate

variable {X : Type u} {T : Type v} [DecidableEq X] (vars : T → List X)

/-- One operation: the branch after it, and the branches that it makes. Handing out a term and handing out a
copy of it are the same here: whoever gets it has what it reaches, with the values of this moment. -/
def step (s : Separate X T) : Op X T → Separate X T × List (Separate X T)
  | .make x => (if x ∈ s.now.known then s else {s with now := s.now.make x}, [])
  | .bind x t =>
    (if x ∈ s.now.known ∧ ∀ y ∈ vars t, y ∈ s.now.known then {s with now := s.now.bind x t} else s, [])
  | .read _ => (s, [])
  | .leave => ({s with left := s.now :: s.left}, [])
  | .back => (match s.left with
    | [] => s
    | e :: older => ⟨e, older⟩, [])
  | .cut n => ({s with left := s.left.drop n}, [])
  | .escape t | .copy t =>
    (s, if ∀ y ∈ vars t, y ∈ s.now.known then [⟨s.now.part vars t, []⟩] else [])
  | .detach n => match s.left[n]? with
    | none => (s, [])
    | some e => ({s with left := s.left.eraseIdx n}, [⟨e, []⟩])
  | .tidy => (s, [])

/-- What the branch gets when it asks for `x`. -/
def look (s : Separate X T) (x : X) : Option (Option T) := s.now.look x

end Separate

/-! ## A store of versions -/

/-- **A store that any number of readers can read**, seen from outside: whoever has a version finds in
it which variables are there, and what they are bound to. Adding makes a new version. The old one stays
what it was. For the terms of MeTTa `Languages.MeTTa.BindingVersions` has such a store. -/
structure Versions (X : Type u) (T : Type v) (S : Type w) [DecidableEq X] where
  /-- The version with nothing in it. -/
  start : S
  /-- `none` if `x` is not there, `some none` if it is there and free, `some (some t)` if it is bound
  to `t`. -/
  find : S → X → Option (Option T)
  /-- The version in which `x` is there, free or bound. -/
  add : S → X → Option T → S
  find_start : ∀ x, find start x = none
  find_add : ∀ v x c, find (add v x c) = Function.update (find v) x (some c)

namespace Versions

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X]

/-- A store of versions realizes logical writes, so the laws of binding stores hold of it. -/
def toBindingStore (store : Versions X T S) :
    BindingStore (X → Option (Option T)) S (X × Option T) where
  denote := store.find
  logicalWrite σ entry := Function.update σ entry.1 (some entry.2)
  write v entry := store.add v entry.1 entry.2
  write_exact v entry := store.find_add v entry.1 entry.2

/-- The simplest such store: a version is the list of what was added, the newest first. Two versions
with the same past share it. -/
def lists : Versions X T (List (X × Option T)) where
  start := []
  find v x := v.lookup x
  add v x c := (x, c) :: v
  find_start _ := rfl
  find_add v x c := by
    funext y
    by_cases same : y = x
    · subst same
      simp
    · simp [List.lookup_cons, same, beq_eq_false_iff_ne.mpr same]

end Versions

/-! ## The machine: cells with a log, and a version -/

/-- What stands in the cell of a variable. -/
inductive Cell (T : Type v) where
  | free
  | bound (t : T)
  /-- The variable has moved: what it is bound to stands in the version that the branch has. -/
  | moved
  deriving DecidableEq

/-- The cell of a variable that is free or bound. -/
def Cell.of {T : Type v} : Option T → Cell T
  | none => .free
  | some t => .bound t

/-- Has the variable of this cell moved? -/
def Cell.gone {T : Type v} : Cell T → Bool
  | .moved => true
  | _ => false

/-- What the machine keeps for an alternative: how long the log was, which variables there were, and
the version that the branch had. -/
structure Alternative (X : Type u) (S : Type w) where
  mark : ℕ
  known : List X
  shared : S

/-- A branch of the machine: its variables, the newest first; their cells, with the log; the version
that it has; and the alternatives that it has left, the newest first. Nobody else reads the cells. -/
structure Branch (X : Type u) (T : Type v) (S : Type w) where
  known : List X := []
  cells : Keyed (fun _ : X => Cell T) := ⟨fun _ => .free, []⟩
  shared : S
  left : List (Alternative X S) := []

section Machine

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] (store : Versions X T S)
  (vars : T → List X)

/-- The term to which `x` is bound, read from its cell, and if the variable has moved, from the
version `v`. -/
def content (cells : X → Cell T) (v : S) (x : X) : Option T :=
  match cells x with
  | .free => none
  | .bound t => some t
  | .moved => (store.find v x).join

namespace Branch

/-- What the branch gets when it asks for `x`. -/
def look (b : Branch X T S) (x : X) : Option (Option T) :=
  if x ∈ b.known then some (content store b.cells.store b.shared x) else none

/-- What `t` reaches in this branch. -/
def reached (b : Branch X T S) (t : T) : Finset X :=
  VariableCells.reached vars (b.look store) b.known.length t

/-- Was the variable there when the newest alternative was left? -/
def older (b : Branch X T S) (x : X) : Bool :=
  match b.left with
  | [] => false
  | a :: _ => decide (x ∈ a.known)

/-- **Every change of a cell.** If the variable is older than the newest alternative, the log gets a
record of what stood there. If it is younger, no record is needed: no alternative has it. -/
def write (b : Branch X T S) (x : X) (c : Cell T) : Branch X T S :=
  {b with cells := if b.older x then b.cells.write x c else ObservedUndoLog.replace b.cells x c}

/-- One variable moves into the version, with its value. Its cell is changed like any other: with a
record if the variable is older than the newest alternative. -/
def moveOne (b : Branch X T S) (x : X) : Branch X T S :=
  match b.cells.store x with
  | .moved => b
  | _ => {b.write x .moved with
      shared := store.add b.shared x (content store b.cells.store b.shared x)}

/-- The variables in `R` move into the version, one after the other. -/
def move (b : Branch X T S) (R : Finset X) : Branch X T S :=
  (b.known.filter (· ∈ R)).foldl (moveOne store) b

/-- Bind a variable. If it has a cell, this is one write. If it has moved, its new value goes into the
version, and what the value reaches has to move first. -/
def bind (b : Branch X T S) (x : X) (t : T) : Branch X T S :=
  match b.cells.store x with
  | .moved =>
    let b' := b.move store (b.reached store vars t)
    {b' with shared := store.add b'.shared x (some t)}
  | _ => b.write x (.bound t)

/-- Go back: undo the log down to the mark, and take the variables and the version that were there. -/
def back (b : Branch X T S) : Branch X T S :=
  match b.left with
  | [] => b
  | a :: older => ⟨a.known, b.cells.rollback restore a.mark, a.shared, older⟩

/-- Drop the records since the newest alternative of variables that it did not have. Without an
alternative no record is of use. Records can become useless when an alternative is cut. -/
def tidy (b : Branch X T S) : Branch X T S :=
  match b.left with
  | [] => {b with cells := ⟨b.cells.store, []⟩}
  | a :: _ => {b with cells := ⟨b.cells.store,
      b.cells.log.take a.mark ++ (b.cells.log.drop a.mark).filter fun r => decide (r.1 ∈ a.known)⟩}

/-- One operation: the branch after it, and the branches that it makes. An alternative that goes on by
itself gets a copy of the cells, with the records down to its mark undone in it. -/
def step (b : Branch X T S) : Op X T → Branch X T S × List (Branch X T S)
  | .make x =>
    (if x ∈ b.known then b
      else {b with known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free}, [])
  | .bind x t => (if x ∈ b.known ∧ ∀ y ∈ vars t, y ∈ b.known then b.bind store vars x t else b, [])
  | .read _ => (b, [])
  | .leave => ({b with left := ⟨b.cells.log.length, b.known, b.shared⟩ :: b.left}, [])
  | .back => (b.back, [])
  | .cut n => ({b with left := b.left.drop n}, [])
  | .escape t =>
    if ∀ y ∈ vars t, y ∈ b.known then
      let R := b.reached store vars t
      let b' := b.move store R
      (b', [⟨b.known.filter (· ∈ R), ⟨fun _ => .moved, []⟩, b'.shared, []⟩])
    else (b, [])
  | .copy t =>
    (b, if ∀ y ∈ vars t, y ∈ b.known then
      [⟨b.known.filter (· ∈ b.reached store vars t),
        ⟨fun x => .of (content store b.cells.store b.shared x), []⟩, store.start, []⟩]
      else [])
  | .detach n => match b.left[n]? with
    | none => (b, [])
    | some a => ({b with left := b.left.eraseIdx n},
        [⟨a.known, ⟨(b.cells.rollback restore a.mark).store, []⟩, a.shared, []⟩])
  | .tidy => (b.tidy, [])

end Branch

/-- One branch that has no variable yet. -/
def begin : List (Branch X T S) := [{shared := store.start}]

end Machine

end Mettapedia.Machines.VariableCells
