module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControl

/-!
# When a condition needs no alternative

For `( C -> T ; E )` Prolog's search keeps an alternative: `E`, in the store from before `C`. This
module says when it can be left out, so that the goal is a plain branch, and what has to be kept
otherwise. The search and its rules are those of `ClausesWithControl`.

## A condition decides alone

Run `C` as a query of its own (`alone`). It *comes to* its first answer, to failure or to an error
(`ComesTo`), to one of them at most (`comesTo_unique`), or it runs for ever and has no answer.

* `ifThenElse_decided`: in its place it comes to the same. The search goes on with `T` in the store
  of that answer, with `E` in the store from before, or ends with the error, and nothing of `C`
  stays. So it does not matter how many answers `C` has or what they bind, only what it comes to.
  A condition that comes to nothing is never left (`ifThenElse_undecided`).
* `ifThen_decided`, `neg_decided`, `once_decided`: the same for the other goals with a condition.
  After `*->` the other answers of `C` stay, and only `E` goes (`softIfThenElse_decided`).
* `steps_within`, `runs_alone`: the reason. A body runs in its place as it runs alone, and touches
  neither the goals behind it nor the branches below it.

## When the alternative is needed

* `else_needed_iff`: the exact condition on one input, for any `C`. Without the alternative the
  search is the same to its caller exactly if `C` does not fail there, or if it does not matter
  whether `E` runs. So the alternative is there for one thing only, to go on when `C` has failed.
* `plain_branch`: a condition that consists of tests, primitives and unifications is decided in one
  step. It never needs an alternative, whatever it binds and whether it raises an error or not. When
  it fails, the branch goes to `E` in the store from before.
* `plain_branch_without_undo_iff`: must that store be put back? The exact condition on one input,
  for a caller who sees of an answer what `read` tells: not if the condition succeeds or raises, and
  not if this caller cannot tell `E` in the store that is left from `E` in the store from before.
* `needs_no_undo_iff`: the exact condition for `C` by itself, whatever stands around it: where `C`
  fails, it has bound nothing. Tests are so (`lastStore_of_tests`), and also tests followed by one
  goal that binds, if this goal binds nothing when it fails (`lastStore_of_tests_then_one`).

A condition that calls is in between. While it runs, `E` waits directly below the branches of `C`,
and nothing touches it (`steps_within`); it is taken up when `C` has failed and dropped when `C` has
an answer. So it is one record with the place where `E` starts and the store from before, like a
return address for failure, however many alternatives `C` opens.

## What is not covered

Whether a condition fails is not decidable, so `else_needed_iff` is no test for a compiler;
`plain_branch`, `lastStore_of_tests` and `lastStore_of_tests_then_one` are. That a goal *binds
nothing when it fails* is a property of the unifier (`broken` in `lastStore`), and is assumed where
it is used. All this is about the store in which `E` starts. Whether an older alternative still
wants a binding undone that a condition made is another question, and so is how a store is put back
(`Machines.MarkedUndoLog`).

## Related work

Compilers of Prolog treat conditions apart that consist only of arithmetic comparisons and type
tests (*SICStus Prolog User's Manual*, section *Conditionals and Disjunction*). In Mercury a
condition that has at most one answer returns whether it has succeeded, and the caller branches on
it; for any other condition the caller notes in its own frame where to go on when the condition has
failed (Z. Somogyi, F. Henderson and T. Conway, *The execution algorithm of Mercury, an efficient
purely declarative logic programming language*, Journal of Logic Programming 29, 1996, section 3.6).
Not found there are exact conditions, and proofs for a caller who also sees endless runs and errors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (TemplateLanguage StoreAlgebra)
open Mettapedia.GSLT.Dynamics.ObservationQualified
open Search.Commitment
open ClausesAsEquations (StrictRun asSequenceOrError)

/-! ## A search inside another search -/

section Within

variable {A σ ε : Type}

/-- A search over the goals `A`, each branch at its node of the search tree. -/
abbrev TreeSearch (A σ ε : Type) := Progress (List ℕ) σ (Branch A σ (List ℕ)) ε

/-- What waits, if the goals `K` come after it. -/
def continued {S : Type} (K : List (Pending A S)) : σ ⊕ Branch A σ S → σ ⊕ Branch A σ S
  | .inl τ => .inr ⟨K, τ⟩
  | .inr b => .inr ⟨b.goals ++ K, b.store⟩

theorem rename_continued {S T : Type} (f : S → T) (K : List (Pending A S)) (x : σ ⊕ Branch A σ S) :
    renameItem f (continued K x) = continued (K.map (rename f)) (renameItem f x) := by
  rcases x with τ | ⟨goals, τ⟩
  · rfl
  · simp only [continued, renameItem_inr, rename_branch, List.map_append]

/-- The move of a branch, if the goals `K` come after it. -/
def continuedMove {S : Type} (K : List (Pending A S)) :
    Move (Branch A σ) σ ε S → Move (Branch A σ) σ ε S
  | .answer τ => .next ⟨K, τ⟩
  | .next b => .next ⟨b.goals ++ K, b.store⟩
  | .split xs => .split (xs.map (continued (K.map (rename some))))
  | .fork b b' => .fork ⟨b.goals ++ K.map (rename Inside.outer), b.store⟩ ⟨b'.goals ++ K, b'.store⟩
  | .commit s b => .commit s ⟨b.goals ++ K, b.store⟩
  | .raise e => .raise e

/-- **What a branch does next does not depend on the goals that come after its first.** -/
theorem control_append (atomic : Atomic A σ ε) {S : Type} (p : Pending A S)
    (left K : List (Pending A S)) (τ : σ) :
    control atomic S ⟨p :: (left ++ K), τ⟩ =
      continuedMove K (control atomic S ⟨p :: left, τ⟩) := by
  cases p with
  | atom a =>
      simp only [control]
      cases atomic a τ with
      | error e => rfl
      | ok bodies =>
          simp only [continuedMove, List.map_map, List.map_append, Function.comp_def, continued,
            List.append_assoc]
  | _ => simp [control, continuedMove, continued]

/-- A branch that has a goal left gives no answer yet, and neither does a branch that it splits
into. -/
theorem control_no_answer (atomic : Atomic A σ ε) {S : Type} (p : Pending A S)
    (left : List (Pending A S)) (τ : σ) :
    (∀ υ, control atomic S ⟨p :: left, τ⟩ ≠ .answer υ) ∧
      ∀ xs, control atomic S ⟨p :: left, τ⟩ = .split xs → ∀ υ, .inl υ ∉ xs := by
  cases p with
  | atom a =>
      simp only [control]
      cases atomic a τ with
      | error e => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
      | ok bodies =>
          refine ⟨fun _ h => (nomatch h), ?_⟩
          rintro _ ⟨rfl⟩ υ member
          obtain ⟨_, _, same⟩ := List.mem_map.mp member
          cases same
  | fail | disj l r s | ifThen t y s =>
      refine ⟨fun _ h => (nomatch h), ?_⟩
      rintro _ ⟨rfl⟩ υ member
      simp at member
  | commit s | ifThenElse t y n s | softIfThenElse t y n s =>
      exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- A branch of a search that runs at the node `u`, if the goals `K` come after it. -/
def within (u : List ℕ) (K : List (Pending A (List ℕ)))
    (e : List ℕ × (σ ⊕ Branch A σ (List ℕ))) : List ℕ × (σ ⊕ Branch A σ (List ℕ)) :=
  (u ++ e.1, continued K (renameItem (u ++ ·) e.2))

/-- **A search that runs at the node `u` of another one**, before the goals `K` and while `rest`
waits. An error stops both. -/
def placed (u : List ℕ) (K : List (Pending A (List ℕ))) (found : List σ)
    (rest : List (List ℕ × (σ ⊕ Branch A σ (List ℕ)))) (raised : Option ε) (c : TreeSearch A σ ε) :
    TreeSearch A σ ε :=
  match c.raised with
  | some e => ⟨found, [], some e⟩
  | none => ⟨found, c.pending.map (within u K) ++ rest, raised⟩

theorem place_within (u w : List ℕ) (K : List (Pending A (List ℕ)))
    (xs : List (σ ⊕ Branch A σ (Option (List ℕ)))) (i : ℕ) :
    addresses.place (u ++ w) i
        ((xs.map (renameItem (Option.map (u ++ ·)))).map (continued (K.map (rename some)))) =
      (addresses.place w i xs).map (within u K) := by
  have after : (K.map (rename some)).map (rename (addresses.inSplit (u ++ w))) = K := by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => Scoped.rename_rename _ _ p).trans (map_rename_id K)
  have names : addresses.inSplit (u ++ w) ∘ Option.map (u ++ ·) =
      (u ++ ·) ∘ addresses.inSplit w := by
    funext s
    cases s <;> rfl
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, Naming.place, ih, within, List.length_map, rename_continued, after,
        renameItem_renameItem, names, List.cons.injEq, Prod.mk.injEq, and_true]
      exact List.append_assoc u w [i]

variable {u w : List ℕ} {K : List (Pending A (List ℕ))} {found : List σ}
  {rest others : List (List ℕ × (σ ⊕ Branch A σ (List ℕ)))} {raised : Option ε}

/-- A move makes of the search in its place what it makes of the search alone. -/
theorem act_within (found' : List σ) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (m : Move (Branch A σ) σ ε (List ℕ)) (goesOn : ∀ υ, m ≠ .answer υ) :
    addresses.act found raised (u ++ w) (others.map (within u K) ++ rest)
        (continuedMove K (m.rename (u ++ ·))) =
      placed u K found rest raised (addresses.act found' none w others m) := by
  cases m with
  | answer υ => exact absurd rfl (goesOn υ)
  | next b => rfl
  | raise e => rfl
  | split xs =>
      simp only [Move.rename, continuedMove, Naming.act, placed, place_within, List.map_append,
        List.append_assoc]
  | fork b b' =>
      have after : (K.map (rename Inside.outer)).map (rename (addresses.inFork (u ++ w))) = K := by
        rw [List.map_map]
        exact (List.map_congr_left fun p _ => Scoped.rename_rename _ _ p).trans (map_rename_id K)
      have names : addresses.inFork (u ++ w) ∘ Inside.map (u ++ ·) =
          (u ++ ·) ∘ addresses.inFork w := by
        funext s
        cases s with
        | outer s => rfl
        | whole => rfl
        | first => exact List.append_assoc u w [0]
        | second => exact List.append_assoc u w [1]
      have first : (.inr (rename (addresses.inFork (u ++ w))
          (⟨(rename (Inside.map (u ++ ·)) b).goals ++ K.map (rename Inside.outer), b.store⟩ :
            Branch A σ (Inside (List ℕ)))) : σ ⊕ Branch A σ (List ℕ)) =
          continued K (renameItem (u ++ ·) (.inr (rename (addresses.inFork w) b))) := by
        have moved := rename_continued (addresses.inFork (u ++ w)) (K.map (rename Inside.outer))
          (renameItem (Inside.map (u ++ ·)) (.inr b : σ ⊕ Branch A σ (Inside (List ℕ))))
        rw [after, renameItem_renameItem, names, ← renameItem_renameItem] at moved
        exact moved
      simp only [Move.rename, continuedMove, Naming.act, placed, List.map_cons, List.cons_append,
        within, Progress.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      exact ⟨⟨List.append_assoc u w [0], first⟩, List.append_assoc u w [1], rfl⟩
  | commit s b =>
      have stays : rest.filter (fun e => !addresses.covers (u ++ s) e.1) = rest := by
        refine List.filter_eq_self.mpr fun e member => ?_
        have apart : ¬ u ++ s <+: e.1 := fun inside =>
          outside e member ((List.prefix_append u s).trans inside)
        simp only [addresses, apart, decide_false, Bool.not_false]
      have inside : (others.map (within u K)).filter (fun e => !addresses.covers (u ++ s) e.1) =
          (others.filter fun e => !addresses.covers s e.1).map (within u K) := by
        rw [List.filter_map]
        refine congrArg (List.map (within u K)) (List.filter_congr fun e _ => ?_)
        simp only [Function.comp_apply, within, addresses, List.prefix_append_right_inj]
      simp only [Move.rename, continuedMove, Naming.act, placed, List.filter_append, stays, inside,
        List.map_cons, List.cons_append]
      rfl

/-- The next branch has a goal left, and no error has stopped the search. -/
def Busy (c : TreeSearch A σ ε) : Prop :=
  c.raised = none ∧ ∃ w p left τ rest, c.pending = (w, .inr ⟨p :: left, τ⟩) :: rest

variable {atomic : Atomic A σ ε} {rules : List σ → Rules (Branch A σ) σ ε}

/-- **A search runs in its place as it runs alone**, as long as it has goals: the goals that come
after it and the branches that wait below it only wait. -/
theorem step_within (same : rules found = control atomic) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    {c : TreeSearch A σ ε} (busy : Busy c) :
    step addresses rules (placed u K found rest raised c) =
      placed u K found rest raised (step addresses (fun _ => control atomic) c) := by
  rcases c with ⟨found', pending, raised'⟩
  obtain ⟨calm, w, p, left, τ, others, shape⟩ := busy
  dsimp only at calm shape
  subst calm shape
  have moves : rules found (List ℕ)
      ⟨rename (u ++ ·) p :: (left.map (rename (u ++ ·)) ++ K), τ⟩ =
        continuedMove K ((control atomic (List ℕ) ⟨p :: left, τ⟩).rename (u ++ ·)) := by
    rw [same, control_append]
    exact congrArg (continuedMove K)
      (control_natural atomic (List ℕ) (List ℕ) (u ++ ·) ⟨p :: left, τ⟩)
  have acted := act_within (K := K) (found := found) (raised := raised) (w := w) (others := others)
    found' outside (control atomic (List ℕ) ⟨p :: left, τ⟩) (control_no_answer atomic p left τ).1
  rw [← moves] at acted
  exact acted

theorem steps_within (same : rules found = control atomic) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (n : ℕ) (c : TreeSearch A σ ε)
    (busy : ∀ j < n, Busy ((step addresses fun _ => control atomic)^[j] c)) :
    (step addresses rules)^[n] (placed u K found rest raised c) =
      placed u K found rest raised ((step addresses fun _ => control atomic)^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        step_within (c := c) same outside (busy 0 (Nat.succ_pos n)), ih]
      intro j before
      have next := busy (j + 1) (Nat.succ_lt_succ before)
      rwa [Function.iterate_succ_apply] at next

end Within

/-! ## What a condition comes to -/

section Alone

variable {A σ ε : Type} (atomic : Atomic A σ ε)

/-- **A body run as a query of its own**: its search from the store `τ`, after `n` steps. -/
def alone (c : Body A) (τ : σ) (n : ℕ) : TreeSearch A σ ε :=
  (step addresses fun _ => control atomic)^[n] ⟨[], [([], .inr ⟨c.goals [], τ⟩)], none⟩

/-- What a search has come to, if it has: its first answer, an error before any answer, or its end
without an answer. -/
def outcome? (c : TreeSearch A σ ε) : Option (Outcome σ ε) :=
  match c.found, c.raised, c.pending with
  | υ :: _, _, _ => some (.yes υ)
  | [], some e, _ => some (.raise e)
  | [], none, [] => some .no
  | [], none, _ :: _ => none

/-- **What a body comes to**: the first answer of its search, or failure, or an error. If its search
never ends and has no answer, it comes to nothing. -/
def ComesTo (c : Body A) (τ : σ) (o : Outcome σ ε) : Prop :=
  ∃ n, outcome? (alone atomic c τ n) = some o

/-- No answer has been found, none waits, and an error has left no branch. -/
def Quiet (c : TreeSearch A σ ε) : Prop :=
  c.found = [] ∧ (∀ w υ, (w, .inl υ) ∉ c.pending) ∧ (c.raised ≠ none → c.pending = [])

theorem quiet_step {c : TreeSearch A σ ε} (busy : Busy c) (quiet : Quiet c) :
    Quiet (step addresses (fun _ => control atomic) c) := by
  rcases c with ⟨found, pending, raised⟩
  obtain ⟨calm, w, p, left, τ, others, shape⟩ := busy
  dsimp only at calm shape
  subst calm shape
  obtain ⟨nothing, noAnswer, _⟩ := quiet
  dsimp only at nothing noAnswer
  subst nothing
  obtain ⟨first, split⟩ := control_no_answer atomic p left τ
  have waits : ∀ w υ, (w, .inl υ) ∉ others := fun w υ member =>
    noAnswer w υ (List.mem_cons_of_mem _ member)
  change Quiet (addresses.act [] none w others (control atomic _ ⟨p :: left, τ⟩))
  cases move : control atomic (List ℕ) ⟨p :: left, τ⟩ with
  | answer υ => exact absurd move (first υ)
  | raise e => exact ⟨rfl, by simp [Naming.act], fun _ => rfl⟩
  | next b =>
      refine ⟨rfl, fun v υ member => ?_, fun error => absurd rfl error⟩
      rcases List.mem_cons.mp member with shape | member
      · simp at shape
      · exact waits v υ member
  | split xs =>
      refine ⟨rfl, fun v υ member => ?_, fun error => absurd rfl error⟩
      rcases List.mem_append.mp member with member | member
      · obtain ⟨_, _, x, inside, _, _, shape⟩ := mem_place member
        cases x with
        | inl υ' => exact split xs move υ' inside
        | inr b => simp at shape
      · exact waits v υ member
  | fork b b' =>
      refine ⟨rfl, fun v υ member => ?_, fun error => absurd rfl error⟩
      rcases List.mem_cons.mp member with shape | member
      · simp at shape
      · rcases List.mem_cons.mp member with shape | member
        · simp at shape
        · exact waits v υ member
  | commit s b =>
      refine ⟨rfl, fun v υ member => ?_, fun error => absurd rfl error⟩
      rcases List.mem_cons.mp member with shape | member
      · simp at shape
      · exact waits v υ (List.mem_filter.mp member).1

variable {atomic} {c : Body A} {τ : σ}

theorem alone_add (m d : ℕ) :
    alone atomic c τ (m + d) =
      (step addresses fun _ => control atomic)^[d] (alone atomic c τ m) := by
  rw [alone, alone, Nat.add_comm, Function.iterate_add_apply]

theorem quiet_while_busy (m : ℕ) (busy : ∀ j < m, Busy (alone atomic c τ j)) :
    Quiet (alone atomic c τ m) := by
  induction m with
  | zero => exact ⟨rfl, by simp [alone], fun error => absurd rfl error⟩
  | succ m ih =>
      rw [alone, Function.iterate_succ_apply']
      exact quiet_step atomic (busy m (Nat.lt_succ_self m))
        (ih fun j before => busy j (Nat.lt_succ_of_lt before))

theorem outcome_of_busy {c : TreeSearch A σ ε} (busy : Busy c) (quiet : Quiet c) :
    outcome? c = none := by
  rcases c with ⟨found, pending, raised⟩
  obtain ⟨calm, w, p, left, τ, others, shape⟩ := busy
  obtain ⟨nothing, _, _⟩ := quiet
  dsimp only at calm shape nothing
  subst calm shape nothing
  rfl

/-- The search after `m` steps, when it had a goal to do before each of them and has none now: its
next branch has an answer, or nothing waits, or an error has stopped it. -/
def DecidedAt (atomic : Atomic A σ ε) (c : Body A) (τ : σ) (m : ℕ) (o : Outcome σ ε) : Prop :=
  (∀ j < m, Busy (alone atomic c τ j)) ∧
    match o with
    | .yes υ => (alone atomic c τ m).raised = none ∧
        ∃ w rest, (alone atomic c τ m).pending = (w, .inr ⟨[], υ⟩) :: rest
    | .no => (alone atomic c τ m).raised = none ∧ (alone atomic c τ m).pending = []
    | .raise e => (alone atomic c τ m).raised = some e

/-- A search that has no goal to do for the first time has come to something, and that is what it
has come to ever after. -/
theorem decided_of_not_busy {m : ℕ} (busy : ∀ j < m, Busy (alone atomic c τ j))
    (idle : ¬ Busy (alone atomic c τ m)) :
    ∃ o, DecidedAt atomic c τ m o ∧
      outcome? (alone atomic c τ (m + 2)) = some o ∧
      ∀ n ≥ m, ∀ o', outcome? (alone atomic c τ n) = some o' →
        o' = o ∧ (∀ υ, o = .yes υ → m + 2 ≤ n) := by
  obtain ⟨nothing, noAnswer, stopped⟩ := quiet_while_busy m busy
  have later (d : ℕ) := alone_add (atomic := atomic) (c := c) (τ := τ) m d
  rcases here : alone atomic c τ m with ⟨found, pending, raised⟩
  rw [here] at nothing noAnswer stopped idle later
  dsimp only at nothing noAnswer stopped
  subst nothing
  have still (ended : pending = []) (n : ℕ) (after : n ≥ m) :
      alone atomic c τ n = ⟨[], pending, raised⟩ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le after
    rw [later, Function.iterate_fixed (step_ended _ _ ended)]
  cases raised with
  | some e =>
      have ended := stopped (Option.some_ne_none e)
      refine ⟨.raise e, ⟨busy, by rw [here]⟩, by rw [still ended _ (by omega)]; rfl,
        fun n after o' comes => ⟨?_, fun υ impossible => by cases impossible⟩⟩
      rw [still ended n after] at comes
      exact (Option.some.inj comes).symm
  | none =>
      match pending, noAnswer, still, idle, later with
      | [], _, still, _, _ =>
          refine ⟨.no, ⟨busy, by rw [here]; exact ⟨rfl, rfl⟩⟩,
            by rw [still rfl _ (by omega)]; rfl,
            fun n after o' comes => ⟨?_, fun υ impossible => by cases impossible⟩⟩
          rw [still rfl n after] at comes
          exact (Option.some.inj comes).symm
      | (w, .inl υ) :: rest, noAnswer, _, _, _ =>
          exact absurd (List.mem_cons_self ..) (noAnswer w υ)
      | (w, .inr ⟨p :: left, υ⟩) :: rest, _, _, idle, _ =>
          exact absurd ⟨rfl, w, p, left, υ, rest, rfl⟩ idle
      | (w, .inr ⟨[], υ⟩) :: rest, _, _, _, later =>
          have recorded (d : ℕ) : outcome? (alone atomic c τ (m + (d + 2))) = some (.yes υ) := by
            rw [later, Function.iterate_add_apply]
            obtain ⟨xs, more⟩ := steps_grow addresses (fun _ => control atomic)
              ((step addresses fun _ => control atomic)^[2]
                (⟨[], (w, .inr ⟨[], υ⟩) :: rest, none⟩ : TreeSearch A σ ε)) d
            have first : ((step addresses fun _ => control atomic)^[2]
                (⟨[], (w, .inr ⟨[], υ⟩) :: rest, none⟩ : TreeSearch A σ ε)).found = [υ] := rfl
            rw [first] at more
            simp only [outcome?, ← more, List.singleton_append]
          refine ⟨.yes υ, ⟨busy, by rw [here]; exact ⟨rfl, w, rest, rfl⟩⟩, recorded 0,
            fun n after o' comes => ?_⟩
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le after
          match d, comes with
          | 0, comes =>
              rw [later] at comes
              exact absurd comes (by simp [outcome?])
          | 1, comes =>
              rw [later] at comes
              exact absurd comes (by simp [outcome?, step, control, Naming.act, Naming.place])
          | d + 2, comes =>
              rw [recorded] at comes
              exact ⟨(Option.some.inj comes).symm, fun _ _ => by omega⟩

/-- A search that has an outcome after `n` steps had it at some step before. -/
theorem decided_at {n : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic c τ n) = some o) :
    ∃ m ≤ n, DecidedAt atomic c τ m o ∧ ∀ υ, o = .yes υ → m + 2 ≤ n := by
  classical
  have stops : ∃ m, ¬ Busy (alone atomic c τ m) := by
    by_contra all
    push Not at all
    rw [outcome_of_busy (all n) (quiet_while_busy n fun j _ => all j)] at comes
    cases comes
  have busy : ∀ j < Nat.find stops, Busy (alone atomic c τ j) := fun j before =>
    not_not.mp (Nat.find_min stops before)
  have before : Nat.find stops ≤ n := by
    by_contra beyond
    have running := busy n (Nat.lt_of_not_le beyond)
    rw [outcome_of_busy running (quiet_while_busy n fun j lt => busy j (by omega))] at comes
    cases comes
  obtain ⟨o', decided, _, unique⟩ := decided_of_not_busy busy (Nat.find_spec stops)
  obtain ⟨rfl, within⟩ := unique n before o comes
  exact ⟨_, before, decided, within⟩

/-- A body comes to one outcome at most. -/
theorem comesTo_unique {o o' : Outcome σ ε} (comes : ComesTo atomic c τ o)
    (comes' : ComesTo atomic c τ o') : o = o' := by
  classical
  obtain ⟨n, here⟩ := comes
  obtain ⟨n', there⟩ := comes'
  have stops : ∃ m, ¬ Busy (alone atomic c τ m) := by
    by_contra all
    push Not at all
    rw [outcome_of_busy (all n) (quiet_while_busy n fun j _ => all j)] at here
    cases here
  have busy : ∀ j < Nat.find stops, Busy (alone atomic c τ j) := fun j before =>
    not_not.mp (Nat.find_min stops before)
  have before {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic c τ k) = some o) :
      Nat.find stops ≤ k := by
    by_contra beyond
    have running := busy k (Nat.lt_of_not_le beyond)
    rw [outcome_of_busy running (quiet_while_busy k fun j lt => busy j (by omega))] at comes
    cases comes
  obtain ⟨_, _, _, unique⟩ := decided_of_not_busy busy (Nat.find_spec stops)
  exact (unique n (before here) o here).1.trans (unique n' (before there) o' there).1.symm

/-- A body that comes to nothing has a goal to do at every step. -/
theorem busy_forever (never : ∀ o, ¬ ComesTo atomic c τ o) (m : ℕ) :
    Busy (alone atomic c τ m) := by
  induction m using Nat.strong_induction_on with
  | _ m before =>
      by_contra idle
      obtain ⟨o, _, comes, _⟩ := decided_of_not_busy before idle
      exact never o ⟨_, comes⟩

end Alone

/-! ## A condition in its place -/

section InPlace

variable {A σ ε : Type} {atomic : Atomic A σ ε} {rules : List σ → Rules (Branch A σ) σ ε}
  {found : List σ} {u w : List ℕ} {K left : List (Pending A (List ℕ))} {c t y n : Body A}
  {s : List ℕ} {τ : σ} {rest : List (List ℕ × (σ ⊕ Branch A σ (List ℕ)))} {raised : Option ε}

theorem placed_start :
    placed u K found rest raised (alone atomic c τ 0) =
      ⟨found, (u, .inr ⟨c.goals u ++ K, τ⟩) :: rest, raised⟩ := by
  simp [placed, alone, within, continued, rename_branch, Body.map_goals]

/-- **A body does in its place what it does alone.** If its search alone comes to `o`, then in its
place, before the goals `K` and above the branches that wait, it comes to the same: to `K` in the
store of its first answer, with its other branches still waiting above the rest; to the rest, if it
fails; or to the error. -/
theorem runs_alone (same : rules found = control atomic) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic c τ k) = some o) :
    ∃ m ≤ k, (∀ υ, o = .yes υ → m + 2 ≤ k) ∧
      match o with
      | .yes υ => ∃ v others, (∀ e ∈ others, u <+: e.1) ∧
          (step addresses rules)^[m] ⟨found, (u, .inr ⟨c.goals u ++ K, τ⟩) :: rest, raised⟩ =
            ⟨found, (u ++ v, .inr ⟨K, υ⟩) :: (others ++ rest), raised⟩
      | .no =>
          (step addresses rules)^[m] ⟨found, (u, .inr ⟨c.goals u ++ K, τ⟩) :: rest, raised⟩ =
            ⟨found, rest, raised⟩
      | .raise e =>
          (step addresses rules)^[m] ⟨found, (u, .inr ⟨c.goals u ++ K, τ⟩) :: rest, raised⟩ =
            ⟨found, [], some e⟩ := by
  obtain ⟨m, before, ⟨busy, decided⟩, within⟩ := decided_at comes
  have along := steps_within (K := K) (raised := raised) same outside m
    ⟨[], [([], .inr ⟨c.goals [], τ⟩)], none⟩ busy
  have start := placed_start (atomic := atomic) (u := u) (K := K) (found := found) (rest := rest)
    (raised := raised) (c := c) (τ := τ)
  refine ⟨m, before, within, ?_⟩
  rw [← start]
  cases o with
  | yes υ =>
      obtain ⟨calm, v, others, shape⟩ := decided
      refine ⟨v, others.map (ClausesWithControl.within u K), fun e member => ?_, along.trans ?_⟩
      · obtain ⟨e', _, rfl⟩ := List.mem_map.mp member
        exact List.prefix_append u e'.1
      · change placed u K found rest raised (alone atomic c τ m) = _
        rw [placed, calm, shape]
        rfl
  | no =>
      obtain ⟨calm, ended⟩ := decided
      refine along.trans ?_
      change placed u K found rest raised (alone atomic c τ m) = _
      rw [placed, calm, ended]
      rfl
  | raise e =>
      refine along.trans ?_
      change placed u K found rest raised (alone atomic c τ m) = _
      rw [placed, decided]

/-- A body that comes to nothing never leaves its place: the search finds no other answer and does
not end. -/
theorem never_leaves (same : rules found = control atomic) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (never : ∀ o, ¬ ComesTo atomic c τ o) (m : ℕ) :
    ∃ e others,
      (step addresses rules)^[m] ⟨found, (u, .inr ⟨c.goals u ++ K, τ⟩) :: rest, raised⟩ =
        ⟨found, e :: others, raised⟩ := by
  rw [← placed_start (atomic := atomic)]
  refine (?_ : ∃ e others, _ = _)
  have along := steps_within (K := K) (raised := raised) same outside m
    ⟨[], [([], .inr ⟨c.goals [], τ⟩)], none⟩ fun j _ => busy_forever never j
  obtain ⟨calm, v, p, left, υ, others, shape⟩ := busy_forever never m
  refine ⟨ClausesWithControl.within u K (v, .inr ⟨p :: left, υ⟩),
    others.map (ClausesWithControl.within u K) ++ rest, along.trans ?_⟩
  change placed u K found rest raised (alone atomic c τ m) = _
  rw [placed, calm, shape]
  rfl

/-- The goals of a body mention the scope of its cuts and no other. -/
theorem Body.goals_mentions {S : Type} {s s' : S} {b : Body A} {p : Pending A S}
    (member : p ∈ b.goals s) (mentioned : Mentions p s') : s' = s := by
  induction b with
  | nil => simp [Body.goals] at member
  | fail rest ih | atom a rest ih =>
      rcases List.mem_cons.mp member with rfl | member
      · simp [Mentions, Pending.scope?] at mentioned
      · exact ih member
  | cut rest ih | disj l r rest _ _ ih | ifThen t y rest _ _ ih | ifThenElse t y n rest _ _ _ ih
  | softIfThenElse t y n rest _ _ _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact (Option.some.inj mentioned).symm
      · exact ih member

/-- A branch of a goal, with what is left after the goal, mentions no scope that the goal with what
is left does not mention. -/
theorem goals_above {p : Pending A (List ℕ)} (names : Mentions p s)
    (above : ∀ s', Mentions (⟨p :: left, τ⟩ : Branch A σ (List ℕ)) s' → w <+: s' → s' = w)
    (b : Body A) (υ : σ) : ∀ s', Mentions (⟨b.goals s ++ left, υ⟩ : Branch A σ (List ℕ)) s' →
      w <+: s' → s' = w := by
  rintro s' ⟨q, member, mentioned⟩ inside
  rcases List.mem_append.mp member with member | member
  · obtain rfl := Body.goals_mentions member mentioned
    exact above s' ⟨_, List.mem_cons_self .., names⟩ inside
  · exact above s' ⟨q, List.mem_cons_of_mem _ member, mentioned⟩ inside

/-- Prolog's search opens an if-then-else at the node `w`: the condition below the first edge,
before the arrow and `then`, and `else` below the second. -/
theorem step_ifThenElse (same : rules found = control atomic) :
    step addresses rules ⟨found, (w, .inr ⟨.ifThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
      ⟨found, (w ++ [0], .inr ⟨t.goals (w ++ [0]) ++ .commit w :: (y.goals s ++ left), τ⟩) ::
        (w ++ [1], .inr ⟨n.goals s ++ left, τ⟩) :: rest, raised⟩ := by
  have after : (left.map (rename Inside.outer)).map (rename (addresses.inFork w)) = left := by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => Scoped.rename_rename _ _ p).trans (map_rename_id left)
  simp only [step, same, control, Naming.act, rename_branch, List.map_append, Body.map_goals,
    List.map_cons, rename_commit, after]
  rfl

/-- **A condition decides alone.** Whatever a condition calls, however many answers it has and
whatever it binds: if its search, run as a query of its own, comes to a first answer, to failure or
to an error, then `( C -> T ; E )` comes to `T` in the store of that answer, to `E` in the store
from before, or to the error, and nothing of the condition stays. The search needs no more steps for
it than the condition alone, but one. -/
theorem ifThenElse_decided (same : rules found = control atomic)
    (apart : Apart ((w, (.inr ⟨.ifThenElse t y n s :: left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) ::
      rest))
    {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic t τ k) = some o) :
    ∃ m ≤ k + 1, addresses.view ((step addresses rules)^[m]
        ⟨found, (w, .inr ⟨.ifThenElse t y n s :: left, τ⟩) :: rest, raised⟩) =
      addresses.view (match o with
        | .yes υ => ⟨found, (w, .inr ⟨y.goals s ++ left, υ⟩) :: rest, raised⟩
        | .no => ⟨found, (w, .inr ⟨n.goals s ++ left, τ⟩) :: rest, raised⟩
        | .raise e => ⟨found, [], some e⟩) := by
  obtain ⟨below, above, _⟩ := apart_cons.mp apart
  replace above := above _ rfl
  have inner : ∀ e ∈ rest, ¬ w ++ [0] <+: e.1 := fun e member inside =>
    below e member ((List.prefix_append w [0]).trans inside)
  have outside : ∀ e ∈ (w ++ [1], (.inr ⟨n.goals s ++ left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest,
      ¬ w ++ [0] <+: e.1 := by
    intro e member
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · exact inner e member
  have mentions := goals_above (by exact rfl) above
  obtain ⟨m, before, early, reached⟩ := runs_alone (K := .commit w :: (y.goals s ++ left))
    (raised := raised) same outside comes
  cases o with
  | no =>
      refine ⟨m + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, step_ifThenElse same, reached]
      exact view_deeper (mentions n τ)
  | raise e =>
      refine ⟨m + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, step_ifThenElse same, reached]
  | yes υ =>
      obtain ⟨v, others, inside, reached⟩ := reached
      refine ⟨m + 2, by have := early υ rfl; omega, ?_⟩
      have kept : (others ++ (w ++ [1],
          (.inr ⟨n.goals s ++ left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest).filter
            (fun e => !addresses.covers w e.1) = rest := by
        have gone : others.filter (fun e => !addresses.covers w e.1) = [] := by
          refine List.filter_eq_nil_iff.mpr fun e member => ?_
          have covered : w <+: e.1 := (List.prefix_append w [0]).trans (inside e member)
          simp [addresses, covered]
        have stay : rest.filter (fun e => !addresses.covers w e.1) = rest := by
          refine List.filter_eq_self.mpr fun e member => ?_
          simp [addresses, below e member]
        rw [List.filter_append, gone, List.nil_append, List.filter_cons, stay]
        simp [addresses]
      have closes : step addresses rules ⟨found, (w ++ [0] ++ v,
          .inr ⟨.commit w :: (y.goals s ++ left), υ⟩) :: (others ++ (w ++ [1],
            .inr ⟨n.goals s ++ left, τ⟩) :: rest), raised⟩ =
          ⟨found, (w ++ [0] ++ v, .inr ⟨y.goals s ++ left, υ⟩) :: rest, raised⟩ := by
        simp only [step, same, control, Naming.act, kept]
        rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, step_ifThenElse same, reached,
        closes, List.append_assoc]
      exact view_deeper (mentions y υ)

/-- A condition whose search never ends and has no answer is never left: the whole search finds no
other answer, does not end, and raises no error. -/
theorem ifThenElse_undecided (same : rules found = control atomic)
    (below : ∀ e ∈ rest, ¬ w <+: e.1) (never : ∀ o, ¬ ComesTo atomic t τ o) (m : ℕ) :
    ∃ e others, (step addresses rules)^[m]
        ⟨found, (w, .inr ⟨.ifThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
      ⟨found, e :: others, raised⟩ := by
  cases m with
  | zero => exact ⟨_, _, rfl⟩
  | succ m =>
      rw [Function.iterate_succ_apply, step_ifThenElse same]
      refine never_leaves same (fun e member => ?_) never m
      rcases List.mem_cons.mp member with rfl | member
      · simp
      · exact fun inside => below e member ((List.prefix_append w [0]).trans inside)

/-! ### The other goals that have a condition -/

/-- States of the search with one view have one future. -/
theorem same_future {c c' : TreeSearch A σ ε} (natural : ∀ found, (rules found).Natural)
    (apart : Apart c.pending) (apart' : Apart c'.pending)
    (same : addresses.view c = addresses.view c') (m : ℕ) :
    addresses.view ((step addresses rules)^[m] c) =
      addresses.view ((step addresses rules)^[m] c') := by
  rw [(view_steps addresses_lawful natural (addresses_keep natural) m c apart).2,
    (view_steps addresses_lawful natural (addresses_keep natural) m c' apart').2, same]

/-- Prolog's search opens `( C -> T )` as one branch, and the arrow commits to the node of the
goal. -/
theorem step_ifThen (same : rules found = control atomic) :
    step addresses rules ⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, raised⟩ =
      ⟨found, (w ++ [0], .inr ⟨t.goals w ++ .commit w :: (y.goals s ++ left), τ⟩) :: rest,
        raised⟩ := by
  have after : (left.map (rename some)).map (rename (addresses.inSplit w)) = left := by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => Scoped.rename_rename _ _ p).trans (map_rename_id left)
  simp only [step, same, control, Naming.act, Naming.place, renameItem_inr, rename_branch,
    List.map_append, Body.map_goals, List.map_cons, rename_commit, after]
  rfl

/-- The condition of `( C -> T )` does the same below the node of the goal as at the node itself. -/
theorem ifThen_opens (natural : ∀ found, (rules found).Natural)
    (same : rules found = control atomic)
    (apart : Apart ((w, (.inr ⟨.ifThen t y s :: left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest))
    (m : ℕ) :
    addresses.view ((step addresses rules)^[m + 1]
        ⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, raised⟩) =
      addresses.view ((step addresses rules)^[m]
        ⟨found, (w, .inr ⟨t.goals w ++ .commit w :: (y.goals s ++ left), τ⟩) :: rest, raised⟩) := by
  obtain ⟨below, above, others'⟩ := apart_cons.mp apart
  replace above := above _ rfl
  have opened : ∀ s', Mentions (⟨t.goals w ++ .commit w :: (y.goals s ++ left), τ⟩ :
      Branch A σ (List ℕ)) s' → w <+: s' → s' = w := by
    rintro s' ⟨p, member, mentioned⟩ inside
    rcases List.mem_append.mp member with member | member
    · exact Body.goals_mentions member mentioned
    · rcases List.mem_cons.mp member with rfl | member
      · exact (Option.some.inj mentioned).symm
      · exact goals_above (by exact rfl) above y τ s' ⟨p, member, mentioned⟩ inside
  have moved := (addresses_keep natural).step
    (⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, raised⟩ : TreeSearch A σ ε) apart
  rw [step_ifThen same] at moved
  rw [Function.iterate_succ_apply, step_ifThen same]
  exact same_future (rules := rules) natural moved
    (apart_cons.mpr ⟨below, fun b shape => Sum.inr.inj shape ▸ opened, others'⟩ : Apart
      (⟨found, (w, .inr ⟨t.goals w ++ .commit w :: (y.goals s ++ left), τ⟩) :: rest, raised⟩ :
        TreeSearch A σ ε).pending) (view_deeper opened) m

/-- `( C -> T )` comes to `T` in the store of the first answer of `C`, or it fails, or it raises the
error of `C`. -/
theorem ifThen_decided (natural : ∀ found, (rules found).Natural)
    (same : rules found = control atomic)
    (apart : Apart ((w, (.inr ⟨.ifThen t y s :: left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest))
    {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic t τ k) = some o) :
    ∃ m ≤ k + 1, addresses.view ((step addresses rules)^[m]
        ⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, raised⟩) =
      addresses.view (match o with
        | .yes υ => ⟨found, (w, .inr ⟨y.goals s ++ left, υ⟩) :: rest, raised⟩
        | .no => ⟨found, rest, raised⟩
        | .raise e => ⟨found, [], some e⟩) := by
  obtain ⟨below, above, _⟩ := apart_cons.mp apart
  have mentions := goals_above (by exact rfl) (above _ rfl) y
  obtain ⟨m, before, early, reached⟩ := runs_alone (K := .commit w :: (y.goals s ++ left))
    (raised := raised) same below comes
  cases o with
  | no => exact ⟨m + 1, by omega, by rw [ifThen_opens natural same apart, reached]⟩
  | raise e => exact ⟨m + 1, by omega, by rw [ifThen_opens natural same apart, reached]⟩
  | yes υ =>
      obtain ⟨v, others, inside, reached⟩ := reached
      refine ⟨m + 2, by have := early υ rfl; omega, ?_⟩
      have kept : (others ++ rest).filter (fun e => !addresses.covers w e.1) = rest := by
        have gone : others.filter (fun e => !addresses.covers w e.1) = [] := by
          refine List.filter_eq_nil_iff.mpr fun e member => ?_
          simp [addresses, inside e member]
        have stay : rest.filter (fun e => !addresses.covers w e.1) = rest := by
          refine List.filter_eq_self.mpr fun e member => ?_
          simp [addresses, below e member]
        rw [List.filter_append, gone, List.nil_append, stay]
      have closes : step addresses rules ⟨found, (w ++ v,
          .inr ⟨.commit w :: (y.goals s ++ left), υ⟩) :: (others ++ rest), raised⟩ =
          ⟨found, (w ++ v, .inr ⟨y.goals s ++ left, υ⟩) :: rest, raised⟩ := by
        simp only [step, same, control, Naming.act, kept]
        rfl
      rw [ifThen_opens natural same apart, Function.iterate_succ_apply', reached, closes]
      exact view_deeper (mentions υ)

/-- **Negation as failure**: `\+ G` fails when `G` has an answer, and when `G` fails it goes on in
the store from before `G`. It binds nothing. -/
theorem neg_decided (natural : ∀ found, (rules found).Natural)
    (same : rules found = control atomic) {g : Goal A} {b : Body A}
    (apart : Apart ((w, (.inr ⟨((Goal.neg g).andThen b).goals s ++ left, τ⟩ :
      σ ⊕ Branch A σ (List ℕ))) :: rest))
    {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic g.body τ k) = some o) :
    ∃ m ≤ k + 2, addresses.view ((step addresses rules)^[m]
        ⟨found, (w, .inr ⟨((Goal.neg g).andThen b).goals s ++ left, τ⟩) :: rest, raised⟩) =
      addresses.view (match o with
        | .yes _ => ⟨found, rest, raised⟩
        | .no => ⟨found, (w, .inr ⟨b.goals s ++ left, τ⟩) :: rest, raised⟩
        | .raise e => ⟨found, [], some e⟩) := by
  obtain ⟨m, before, reached⟩ := ifThenElse_decided (raised := raised) same apart comes
  cases o with
  | no => exact ⟨m, by omega, reached⟩
  | raise e => exact ⟨m, by omega, reached⟩
  | yes υ =>
      refine ⟨m + 1, by omega, ?_⟩
      have kept := view_steps addresses_lawful natural (addresses_keep natural) m
        (⟨found, (w, .inr ⟨((Goal.neg g).andThen b).goals s ++ left, τ⟩) :: rest, raised⟩ :
          TreeSearch A σ ε) apart
      have again := view_step addresses_lawful natural _ ((addresses_keep natural).fits _ kept.1)
      rw [Function.iterate_succ_apply']
      refine again.trans ((congrArg (viewStep rules) reached).trans ?_)
      simp only [Naming.view, Naming.viewPending, viewStep, same, renameItem_inr, Body.goals,
        List.cons_append, rename_branch, List.map_cons, rename_fail, control, Seen.act, splitSeen,
        List.nil_append]

/-- **`once G`** goes on after the first answer of `G` and forgets the others. -/
theorem once_decided (natural : ∀ found, (rules found).Natural)
    (same : rules found = control atomic) {g : Goal A} {b : Body A}
    (apart : Apart ((w, (.inr ⟨((Goal.once g).andThen b).goals s ++ left, τ⟩ :
      σ ⊕ Branch A σ (List ℕ))) :: rest))
    {k : ℕ} {o : Outcome σ ε} (comes : outcome? (alone atomic g.body τ k) = some o) :
    ∃ m ≤ k + 1, addresses.view ((step addresses rules)^[m]
        ⟨found, (w, .inr ⟨((Goal.once g).andThen b).goals s ++ left, τ⟩) :: rest, raised⟩) =
      addresses.view (match o with
        | .yes υ => ⟨found, (w, .inr ⟨b.goals s ++ left, υ⟩) :: rest, raised⟩
        | .no => ⟨found, rest, raised⟩
        | .raise e => ⟨found, [], some e⟩) :=
  ifThen_decided natural same apart comes

/-- Prolog's search opens the soft-cut like the if-then-else, but its arrow commits only to the
branch of `else`. -/
theorem step_softIfThenElse (same : rules found = control atomic) :
    step addresses rules ⟨found, (w, .inr ⟨.softIfThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
      ⟨found, (w ++ [0], .inr ⟨t.goals (w ++ [0]) ++
          .commit (w ++ [1]) :: (y.goals s ++ left), τ⟩) ::
        (w ++ [1], .inr ⟨n.goals s ++ left, τ⟩) :: rest, raised⟩ := by
  have after : (left.map (rename Inside.outer)).map (rename (addresses.inFork w)) = left := by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => Scoped.rename_rename _ _ p).trans (map_rename_id left)
  simp only [step, same, control, Naming.act, rename_branch, List.map_append, Body.map_goals,
    List.map_cons, rename_commit, after]
  rfl

/-- **The soft-cut** `( C *-> T ; E )` needs the alternative for `E` only until the first answer of
`C`: then `E` is gone, and the other alternatives of `C` still wait. -/
theorem softIfThenElse_decided (same : rules found = control atomic)
    (below : ∀ e ∈ rest, ¬ w <+: e.1) {k : ℕ} {o : Outcome σ ε}
    (comes : outcome? (alone atomic t τ k) = some o) :
    ∃ m ≤ k + 1,
      match o with
      | .yes υ => ∃ v others, (∀ e ∈ others, w ++ [0] <+: e.1) ∧
          (step addresses rules)^[m]
              ⟨found, (w, .inr ⟨.softIfThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
            ⟨found, (w ++ [0] ++ v, .inr ⟨y.goals s ++ left, υ⟩) :: (others ++ rest), raised⟩
      | .no => (step addresses rules)^[m]
            ⟨found, (w, .inr ⟨.softIfThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
          ⟨found, (w ++ [1], .inr ⟨n.goals s ++ left, τ⟩) :: rest, raised⟩
      | .raise e => (step addresses rules)^[m]
            ⟨found, (w, .inr ⟨.softIfThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
          ⟨found, [], some e⟩ := by
  have outside : ∀ e ∈ (w ++ [1], (.inr ⟨n.goals s ++ left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest,
      ¬ w ++ [0] <+: e.1 := by
    intro e member
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · exact fun inside => below e member ((List.prefix_append w [0]).trans inside)
  obtain ⟨m, before, early, reached⟩ := runs_alone
    (K := .commit (w ++ [1]) :: (y.goals s ++ left)) (raised := raised) same outside comes
  cases o with
  | no => exact ⟨m + 1, by omega, by
      rw [Function.iterate_succ_apply, step_softIfThenElse same, reached]⟩
  | raise e => exact ⟨m + 1, by omega, by
      rw [Function.iterate_succ_apply, step_softIfThenElse same, reached]⟩
  | yes υ =>
      obtain ⟨v, others, inside, reached⟩ := reached
      refine ⟨m + 2, by have := early υ rfl; omega, v, others, inside, ?_⟩
      have kept : (others ++ (w ++ [1],
          (.inr ⟨n.goals s ++ left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest).filter
            (fun e => !addresses.covers (w ++ [1]) e.1) = others ++ rest := by
        have stay : others.filter (fun e => !addresses.covers (w ++ [1]) e.1) = others := by
          refine List.filter_eq_self.mpr fun e member => ?_
          have apart : ¬ w ++ [1] <+: e.1 := by
            obtain ⟨u, shape⟩ := inside e member
            rw [← shape, List.append_assoc, List.prefix_append_right_inj]
            simp
          simp [addresses, apart]
        have stay' : rest.filter (fun e => !addresses.covers (w ++ [1]) e.1) = rest := by
          refine List.filter_eq_self.mpr fun e member => ?_
          have apart : ¬ w ++ [1] <+: e.1 := fun inside =>
            below e member ((List.prefix_append w [1]).trans inside)
          simp [addresses, apart]
        rw [List.filter_append, stay, List.filter_cons, stay']
        simp [addresses]
      have closes : step addresses rules ⟨found, (w ++ [0] ++ v,
          .inr ⟨.commit (w ++ [1]) :: (y.goals s ++ left), υ⟩) :: (others ++ (w ++ [1],
            .inr ⟨n.goals s ++ left, τ⟩) :: rest), raised⟩ =
          ⟨found, (w ++ [0] ++ v, .inr ⟨y.goals s ++ left, υ⟩) :: (others ++ rest), raised⟩ := by
        simp only [step, same, control, Naming.act, kept]
        rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, step_softIfThenElse same,
        reached, closes]

/-! ### When the alternative for `else` is needed -/

/-- A search that has come to a state gives its caller what it gives from there. -/
theorem searchRun_later (natural : ∀ found, (rules found).Natural) {c c' : TreeSearch A σ ε}
    (apart : Apart c.pending) (apart' : Apart c'.pending)
    (quiet : c.raised ≠ none → c.pending = []) {m : ℕ}
    (reach : addresses.view ((step addresses rules)^[m] c) = addresses.view c') :
    (asSequenceOrError σ ε).Equivalent (searchRun rules c') (searchRun rules c) := by
  rw [searchRun_eq_runFrom natural apart, searchRun_eq_runFrom natural apart', ← reach,
    (view_steps addresses_lawful natural (addresses_keep natural) m c apart).2]
  exact runFrom_later (fun raised => (view_waiting c).mpr (quiet raised)) m

/-- Runs that find no other answer, do not end and raise no error are the same to their caller. -/
theorem silent_equivalent {r r' : StrictRun σ ε}
    (silent : ∀ k, r.run.answers k = found ∧ ¬ r.run.ended k ∧ r.raised k = none)
    (silent' : ∀ k, r'.run.answers k = found ∧ ¬ r'.run.ended k ∧ r'.raised k = none) :
    (asSequenceOrError σ ε).Equivalent r r' := by
  rintro ((xs | xs) | e)
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨k, before⟩
      exact ⟨0, by rw [(silent' 0).1, ← (silent k).1]; exact before⟩
    · rintro ⟨k, before⟩
      exact ⟨0, by rw [(silent 0).1, ← (silent' k).1]; exact before⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨k, ended, _⟩
      exact ((silent k).2.1 ended).elim
    · rintro ⟨k, ended, _⟩
      exact ((silent' k).2.1 ended).elim
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨k, error⟩
      exact nomatch (silent k).2.2.symm.trans error
    · rintro ⟨k, error⟩
      exact nomatch (silent' k).2.2.symm.trans error

/-- **The exact condition on one input, for any condition at all**, under which `( C -> T ; E )` may
be run without an alternative for `E`, which makes it `( C -> T )`: `C` does not come to failure
there, or the caller cannot tell the run of `E` from failure. So the alternative is there for one
thing only: to go on when `C` has failed. Neither the answers of `C`, nor what it binds, nor an
error needs it, and nor does a condition that never ends. -/
theorem else_needed_iff (natural : ∀ found, (rules found).Natural)
    (same : rules found = control atomic)
    (apart : Apart ((w, (.inr ⟨.ifThenElse t y n s :: left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) ::
      rest)) :
    (asSequenceOrError σ ε).Equivalent
        (searchRun rules ⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, none⟩)
        (searchRun rules ⟨found, (w, .inr ⟨.ifThenElse t y n s :: left, τ⟩) :: rest, none⟩) ↔
      (ComesTo atomic t τ .no → (asSequenceOrError σ ε).Equivalent
        (searchRun rules ⟨found, rest, none⟩)
        (searchRun rules ⟨found, (w, .inr ⟨n.goals s ++ left, τ⟩) :: rest, none⟩)) := by
  obtain ⟨below, above, others⟩ := apart_cons.mp apart
  replace above := above _ rfl
  have mentions := goals_above (by exact rfl) above
  have apart' : Apart ((w, (.inr ⟨.ifThen t y s :: left, τ⟩ : σ ⊕ Branch A σ (List ℕ))) ::
      rest) := by
    refine apart_cons.mpr ⟨below, ?_, others⟩
    rintro _ ⟨rfl⟩ s' ⟨p, member, mentioned⟩ inside
    rcases List.mem_cons.mp member with rfl | member
    · exact above s' ⟨_, List.mem_cons_self .., mentioned⟩ inside
    · exact above s' ⟨p, List.mem_cons_of_mem _ member, mentioned⟩ inside
  have goesOn (b : Body A) (υ : σ) :
      Apart ((w, (.inr ⟨b.goals s ++ left, υ⟩ : σ ⊕ Branch A σ (List ℕ))) :: rest) :=
    apart_cons.mpr ⟨below, fun _ shape => Sum.inr.inj shape ▸ mentions b υ, others⟩
  have stopped : Apart ([] : List (List ℕ × (σ ⊕ Branch A σ (List ℕ)))) :=
    ⟨List.Pairwise.nil, by simp⟩
  by_cases decided : ∃ o, ComesTo atomic t τ o
  · obtain ⟨o, k, comes⟩ := decided
    obtain ⟨_, _, whole⟩ := ifThenElse_decided (raised := none) same apart comes
    obtain ⟨_, _, short⟩ := ifThen_decided (raised := none) natural same apart' comes
    cases o with
    | yes υ =>
        have whole := searchRun_later natural apart (goesOn y υ) (fun h => absurd rfl h) whole
        have short := searchRun_later natural apart' (goesOn y υ) (fun h => absurd rfl h) short
        exact iff_of_true (fun q => (short q).symm.trans (whole q)) fun fails =>
          nomatch comesTo_unique fails ⟨k, comes⟩
    | raise e =>
        have whole := searchRun_later natural apart stopped (fun h => absurd rfl h) whole
        have short := searchRun_later natural apart' stopped (fun h => absurd rfl h) short
        exact iff_of_true (fun q => (short q).symm.trans (whole q)) fun fails =>
          nomatch comesTo_unique fails ⟨k, comes⟩
    | no =>
        have whole := searchRun_later natural apart (goesOn n τ) (fun h => absurd rfl h) whole
        have short := searchRun_later natural apart' others (fun h => absurd rfl h) short
        exact ⟨fun all _ q => (short q).trans ((all q).trans (whole q).symm),
          fun all q => (short q).symm.trans ((all ⟨k, comes⟩ q).trans (whole q))⟩
  · replace decided : ∀ o, ¬ ComesTo atomic t τ o := fun o comes => decided ⟨o, comes⟩
    refine iff_of_true (silent_equivalent (found := found) (fun k => ?_) fun k => ?_)
      fun fails => (decided _ fails).elim
    · obtain ⟨e, more, reached⟩ : ∃ e more, addresses.view ((step addresses rules)^[k]
          ⟨found, (w, .inr ⟨.ifThen t y s :: left, τ⟩) :: rest, none⟩) =
            (⟨found, e :: more, none⟩ : Seen (Branch A σ) σ ε) := by
        cases k with
        | zero => exact ⟨_, _, rfl⟩
        | succ k =>
            obtain ⟨e, more, reached⟩ := never_leaves (K := .commit w :: (y.goals s ++ left))
              (raised := none) same below decided k
            exact ⟨_, _, by rw [ifThen_opens natural same apart', reached]; rfl⟩
      refine ⟨congrArg Seen.found reached, fun ended => ?_, congrArg Seen.raised reached⟩
      have none := (view_waiting (N := addresses) _).mpr ended.1
      rw [reached] at none
      exact List.cons_ne_nil _ _ none
    · obtain ⟨e, more, reached⟩ := ifThenElse_undecided (y := y) (n := n) (s := s) (left := left)
        (raised := none) same below decided k
      refine ⟨congrArg Progress.found reached, fun ended => ?_, congrArg Progress.raised reached⟩
      have none := ended.1
      rw [reached] at none
      exact List.cons_ne_nil _ _ none

end InPlace

/-! ## The store from before the condition

An alternative for `else` holds two things: where `else` starts, and which store it starts in. A
condition that calls nothing needs nothing kept for the first. What does it need for the second? -/

section From

variable {α ε : Type}

/-- A run whose caller sees of each answer only what `read` tells, for example the values of the
query's variables. -/
def readBy {β : Type} (read : α → β) (r : StrictRun α ε) : StrictRun β ε :=
  ⟨⟨fun n => (r.run.answers n).map read, r.run.ended⟩, r.raised⟩

/-- Who sees less sees no difference where who sees more sees none. -/
theorem readBy_equivalent {β : Type} (read : α → β) {r r' : StrictRun α ε}
    (same : (asSequenceOrError α ε).Equivalent r r') :
    (asSequenceOrError β ε).Equivalent (readBy read r) (readBy read r') := by
  have one {r r' : StrictRun α ε} (same : (asSequenceOrError α ε).Equivalent r r') :
      ∀ question, (asSequenceOrError β ε).read question (readBy read r) →
        (asSequenceOrError β ε).read question (readBy read r') := by
    rintro ((xs | xs) | e)
    · rintro ⟨n, isPrefix⟩
      obtain ⟨ys, before, shape⟩ := List.prefix_map_iff.mp isPrefix
      obtain ⟨m, there⟩ := (iff_of_eq (same (.inl (.delivered ys)))).mp ⟨n, before⟩
      exact ⟨m, shape ▸ there.map read⟩
    · rintro ⟨n, ended, all⟩
      obtain ⟨m, ended', all'⟩ :=
        (iff_of_eq (same (.inl (.completed (r.run.answers n))))).mp ⟨n, ended, rfl⟩
      exact ⟨m, ended', (congrArg (List.map read) all').trans all⟩
    · exact (iff_of_eq (same (.inr e))).mp
  exact fun question => propext ⟨one same question, one (fun q => (same q).symm) question⟩

end From

section Undo

variable {Term Store Rel Op ε : Type}

/-- **The store in which goals that call nothing stop**, if nobody undoes what they bound. A goal
that fails in the store `σ` leaves `broken goal σ`: this is `σ` for a test, and for a unification
that fails as a whole, and more if a unification binds as it goes and fails half-way. -/
def lastStore (S : StoreAlgebra Term Store Op) (R : Errors Term Store Rel Op ε)
    (broken : Local Term Op → Store → Store) : List (Local Term Op) → Store → Store
  | [], σ => σ
  | goal :: goals, σ =>
      match perform S R goal σ with
      | .yes σ' => lastStore S R broken goals σ'
      | _ => broken goal σ

/-- Where the search stands after a condition that calls nothing, when `else` runs in the store
`kept`. -/
def afterCondition (found : List Store) (yes no : Body (Atom Rel Op Term)) (s : Cover)
    (left : List (Pending (Atom Rel Op Term) Cover))
    (rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)) (o : Outcome Store ε)
    (kept : Store) : Seen (Branch (Atom Rel Op Term) Store) Store ε :=
  match o with
  | .yes σ => ⟨found, .inr ⟨yes.goals s ++ left, σ⟩ :: rest, none⟩
  | .no => ⟨found, .inr ⟨no.goals s ++ left, kept⟩ :: rest, none⟩
  | .raise e => ⟨found, [], some e⟩

variable {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} [DecidableEq Rel]
  {P : Program L Rel (Text L Rel Op)} {R : Errors Term Store Rel Op ε}
  {rules : List Store → Rules (Branch (Atom Rel Op Term) Store) Store ε} {found : List Store}
  {goals : List (Local Term Op)} {yes no : Body (Atom Rel Op Term)} {s : Cover} {σ : Store}
  {left : List (Pending (Atom Rel Op Term) Cover)}
  {rest : List (Store ⊕ Branch (Atom Rel Op Term) Store Cover)}
  {broken : Local Term Op → Store → Store}

/-- **A plain branch that puts the store back is Prolog's if-then-else**, for every condition that
calls nothing, whatever it binds and whether it raises an error or not. -/
theorem plain_branch (same : rules found = control (solve L S P R)) :
    (asSequenceOrError Store ε).Equivalent
      (runFrom rules (afterCondition found yes no s left rest (performAll S R goals σ) σ))
      (runFrom rules ⟨found, .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest,
        none⟩) := by
  have opened := runFrom_later (rules := rules) (v := ⟨found,
    .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest, none⟩)
    (fun raised => absurd rfl raised) (branchSteps S R goals σ)
  rw [steps_branch same] at opened
  convert opened using 2
  cases performAll S R goals σ <;> rfl

/-- **The exact condition on one input, for one caller**, under which the branch may leave the store
as the condition left it: the condition does not fail, or this caller cannot tell the run of `else`
from the store that is left from its run from the store before. The caller sees of an answer what
`read` tells; so a binding of a variable that nobody reads any more does no harm. -/
theorem plain_branch_without_undo_iff {V : Type} (read : Store → V)
    (same : rules found = control (solve L S P R)) :
    (asSequenceOrError V ε).Equivalent
        (readBy read (runFrom rules (afterCondition found yes no s left rest
          (performAll S R goals σ) (lastStore S R broken goals σ))))
        (readBy read (runFrom rules
          ⟨found, .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest, none⟩)) ↔
      (performAll S R goals σ = .no → (asSequenceOrError V ε).Equivalent
        (readBy read (runFrom rules
          ⟨found, .inr ⟨no.goals s ++ left, lastStore S R broken goals σ⟩ :: rest, none⟩))
        (readBy read (runFrom rules ⟨found, .inr ⟨no.goals s ++ left, σ⟩ :: rest, none⟩))) := by
  have prolog := readBy_equivalent read (plain_branch (yes := yes) (no := no) (s := s)
    (left := left) (rest := rest) (goals := goals) (σ := σ) same)
  cases came : performAll S R goals σ with
  | yes σ' =>
      rw [came] at prolog
      exact iff_of_true prolog fun impossible => by cases impossible
  | raise e =>
      rw [came] at prolog
      exact iff_of_true prolog fun impossible => by cases impossible
  | no =>
      rw [came] at prolog
      exact ⟨fun same' _ question => (same' question).trans (prolog question).symm,
        fun same' question => (same' rfl question).trans (prolog question)⟩

/-- **The exact condition for a condition by itself**, whatever stands around it, and for a caller
who sees the whole store: where it fails, it leaves the store as it was. -/
theorem needs_no_undo_iff (same : rules found = control (solve L S P R)) :
    (∀ σ, performAll S R goals σ = .no → lastStore S R broken goals σ = σ) ↔
      ∀ σ yes no s left rest, (asSequenceOrError Store ε).Equivalent
        (runFrom rules (afterCondition found yes no s left rest (performAll S R goals σ)
          (lastStore S R broken goals σ)))
        (runFrom rules ⟨found, .inr ⟨.ifThenElse (ofLocals goals) yes no s :: left, σ⟩ :: rest,
          none⟩) := by
  constructor
  · intro whole σ yes no s left rest
    have prolog := plain_branch (yes := yes) (no := no) (s := s) (left := left) (rest := rest)
      (goals := goals) (σ := σ) same
    cases came : performAll S R goals σ with
    | no => rw [came] at prolog; rw [whole σ came]; exact prolog
    | yes σ' => rw [came] at prolog; exact prolog
    | raise e => rw [came] at prolog; exact prolog
  · intro all σ fails
    -- Nothing follows the condition, so that the store after it is the answer.
    have answers (kept : Store) : (runFrom rules (⟨found, [.inr ⟨[], kept⟩], none⟩ :
        Seen (Branch (Atom Rel Op Term) Store) Store ε)).run.answers 2 = found ++ [kept] ∧
        (runFrom rules (⟨found, [.inr ⟨[], kept⟩], none⟩ :
          Seen (Branch (Atom Rel Op Term) Store) Store ε)).run.ended 2 := by
      simp [runFrom, seenRun, viewStep, same, control, Seen.act, splitSeen]
    have prolog := plain_branch (yes := .nil) (no := .nil) (s := (true, [])) (left := [])
      (rest := []) (goals := goals) (σ := σ) same
    have here := all σ .nil .nil (true, []) [] []
    rw [fails] at prolog here
    obtain ⟨n, ended, delivered⟩ := (iff_of_eq ((here (.inl (.completed
      (found ++ [lastStore S R broken goals σ])))).trans (prolog _).symm)).mp
        ⟨2, (answers _).2, (answers _).1⟩
    have stays := viewSteps_ended (rules := rules) (answers σ).2.1 n
    have last := viewSteps_ended (rules := rules) ended.1 2
    rw [← Function.iterate_add_apply] at stays last
    have both : (runFrom rules (⟨found, [.inr ⟨[], σ⟩], none⟩ :
        Seen (Branch (Atom Rel Op Term) Store) Store ε)).run.answers n = found ++ [σ] := by
      rw [← (answers σ).1]
      exact congrArg Seen.found (last.symm.trans ((congrArg (fun k => (viewStep rules)^[k] _)
        (Nat.add_comm 2 n)).trans stays))
    exact (List.singleton_inj.mp (List.append_cancel_left (both.symm.trans delivered))).symm

/-- Whether a goal is a test, which binds nothing. -/
def Local.isTest {X : Type} : Local X Op → Bool
  | .test _ _ => true
  | _ => false

omit [DecidableEq Rel] in
/-- **Tests need no undo.** -/
theorem lastStore_of_tests (tests : ∀ goal ∈ goals, goal.isTest)
    (whole : ∀ goal ∈ goals, ∀ σ, broken goal σ = σ) (σ : Store) :
    lastStore S R broken goals σ = σ := by
  induction goals with
  | nil => rfl
  | cons goal goals ih =>
      have rest := ih (fun g member => tests g (List.mem_cons_of_mem _ member))
        fun g member => whole g (List.mem_cons_of_mem _ member)
      cases goal with
      | prim op args result => exact (Bool.false_ne_true (tests _ (List.mem_cons_self ..))).elim
      | unify left right => exact (Bool.false_ne_true (tests _ (List.mem_cons_self ..))).elim
      | test op args =>
          have here := whole _ (List.mem_cons_self ..) σ
          simp only [lastStore, perform]
          cases R.test op args σ with
          | some e => exact here
          | none =>
              rcases S.test op args σ with _ | _ | _
              · exact here
              · exact here
              · exact rest

omit [DecidableEq Rel] in
/-- **Tests and then one goal that binds need no undo either**, if that goal, when it fails, binds
nothing. What it binds when it succeeds need not be undone for `else`, because then `then` runs; an
older alternative may still want it undone. -/
theorem lastStore_of_tests_then_one {goal : Local Term Op} (tests : ∀ g ∈ goals, g.isTest)
    (whole : ∀ g ∈ goals ++ [goal], ∀ σ, broken g σ = σ) (σ : Store)
    (fails : performAll S R (goals ++ [goal]) σ = .no) :
    lastStore S R broken (goals ++ [goal]) σ = σ := by
  induction goals with
  | nil =>
      have here := whole goal (List.mem_append_right _ (List.mem_singleton_self goal)) σ
      simp only [List.nil_append, lastStore, performAll] at fails ⊢
      cases came : perform S R goal σ with
      | yes σ' => rw [came] at fails; cases fails
      | no => exact here
      | raise e => exact here
  | cons g goals ih =>
      have rest := ih (fun g member => tests g (List.mem_cons_of_mem _ member))
        fun g member => whole g (List.mem_cons_of_mem _ member)
      cases g with
      | prim op args result => exact (Bool.false_ne_true (tests _ (List.mem_cons_self ..))).elim
      | unify left right => exact (Bool.false_ne_true (tests _ (List.mem_cons_self ..))).elim
      | test op args =>
          have here := whole _ (List.mem_cons_self ..) σ
          simp only [List.cons_append, lastStore, performAll, perform] at fails ⊢
          cases raised : R.test op args σ with
          | some e => rw [raised] at fails; cases fails
          | none =>
              rw [raised] at fails
              rcases value : S.test op args σ with _ | _ | _
              · exact here
              · exact here
              · rw [value] at fails
                exact rest fails

end Undo

/-! ## Axioms -/

#print axioms steps_within
#print axioms comesTo_unique
#print axioms runs_alone
#print axioms ifThenElse_decided
#print axioms ifThenElse_undecided
#print axioms ifThen_decided
#print axioms neg_decided
#print axioms once_decided
#print axioms softIfThenElse_decided
#print axioms else_needed_iff
#print axioms plain_branch
#print axioms plain_branch_without_undo_iff
#print axioms needs_no_undo_iff
#print axioms lastStore_of_tests
#print axioms lastStore_of_tests_then_one

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
