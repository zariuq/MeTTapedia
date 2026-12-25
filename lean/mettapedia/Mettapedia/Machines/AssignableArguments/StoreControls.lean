module

public import Mettapedia.Machines.AssignableArguments.Store

/-!
# Controls: the store and its programs

**What SWI-Prolog answers.** Goals that assign, bind, retry and keep values, each as a program here
whose outputs are the answer of SWI-Prolog 10.1.21 (`Answers`). `setarg/3` on a free variable binds
it (`setarg_free`), a term may come to contain itself (`own_argument`), equal terms are not one
(`equal_not_one`), and of two free variables the newer refers to the older (`newer_to_older`). In
two goals the answers differ. In one SWI-Prolog departs from its manual (`undone_newer`). In the
other a free variable that is newer than the argument is stored for good (`lasting_newer`,
`lasting_newer_retried`, `binding_is_undone`).

**What is needed.**
* Each hypothesis of `undone_writes` and of `lasting_writes` (`undone_writes_hypotheses`,
  `lasting_writes_hypotheses`).
* That a new variable gets its first content without a record: a term that is linked for good keeps
  its older variables (`older_variable`), and with a record it loses them
  (`first_content_recorded`).
* The rule of `following_ends`: following need not end when an older variable refers to a newer one
  (`cycle_of_older_to_newer`).
* Each hypothesis of `saved_tests`. What was read inside a location at the save can be stale at the
  retry, and what was read outside is not (`stale_inside`). The state has allocated variables only
  and following ends in it (`stale_unallocated`, `stale_in_circle`); the alternative is there all
  the time and the newest one at the end (`stale_second_save`, `stale_newer_retried`).

The checkers here run a program and test each operation in the state that it meets (`every`). The
other controls use them too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-! ## Checking a program by running it -/

/-- Run a program with the steps `next` and check each operation in the state that it meets. -/
def everyFrom {S : Type*} (next : S → Op F → S) (check : S → Op F → Bool) : S → List (Op F) → Bool
  | _, [] => true
  | s, op :: ops => check s op && everyFrom next check (next s op) ops

theorem of_everyFrom {S : Type*} {next : S → Op F → S} {check : S → Op F → Bool}
    {P : S → Op F → Prop} (right : ∀ s op, check s op = true → P s op) {s : S} {ops : List (Op F)}
    (ok : everyFrom next check s ops = true) :
    ∀ first op rest, ops = first ++ op :: rest → P (first.foldl next s) op := by
  induction ops generalizing s with
  | nil => intro first op rest split; simp at split
  | cons op ops ih =>
    simp only [everyFrom, Bool.and_eq_true] at ok
    rintro (_ | ⟨op', first⟩) op'' rest split
    · obtain ⟨rfl, rfl⟩ := List.cons.inj split
      exact right _ _ ok.1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj split
      exact ih ok.2 first op'' rest rfl

/-- The same with the steps of the model. -/
def every (check : State F → Op F → Bool) : State F → List (Op F) → Bool :=
  everyFrom (fun c op => (step c op).1) check

theorem of_every {check : State F → Op F → Bool} {P : State F → Op F → Prop}
    (right : ∀ c op, check c op = true → P c op) {c : State F} {ops : List (Op F)}
    (ok : every check c ops = true) :
    ∀ first op rest, ops = first ++ op :: rest → P (after c first) op := of_everyFrom right ok

/-- No variable that `r` reaches is among `recorded`; `false` also when the fuel runs out. -/
def clear (σ : ℕ → Option (Ref F)) (recorded : List ℕ) : ℕ → Ref F → Bool
  | 0, _ => false
  | n + 1, .var v => !recorded.contains v && match σ v with
    | some r => clear σ recorded n r
    | none => true
  | n + 1, .shared _ args => args.all (clear σ recorded n)
  | n + 1, .located _ cells => cells.all fun w => clear σ recorded n (.var w)

theorem unrecorded_of_clear {σ : ℕ → Option (Ref F)} {recorded : List ℕ} {r t : Ref F} {w : ℕ}
    (reaches : Reaches σ r t) (at_w : t = .var w) :
    ∀ {n : ℕ}, clear σ recorded n r = true → w ∉ recorded := by
  induction reaches with
  | here =>
    subst at_w
    rintro (_ | n) ok
    · cases ok
    · simp only [clear, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at ok
      exact ok.1
  | bound found _ ih =>
    rintro (_ | n) ok
    · cases ok
    · simp only [clear, found, Bool.and_eq_true] at ok
      exact ih at_w ok.2
  | part mem _ ih =>
    rintro (_ | n) ok
    · cases ok
    · exact ih at_w (List.all_eq_true.1 ok _ mem)
  | cell mem _ ih =>
    rintro (_ | n) ok
    · cases ok
    · exact ih at_w (List.all_eq_true.1 ok _ mem)

/-- What the operation stores for good is settled. The number bounds the depth of the search. -/
def settles (n : ℕ) (c : State F) (op : Op F) : Bool :=
  match op.stores.bind c.value with
  | some r => c.live.all fun e =>
    clear c.heap.store ((c.heap.log.drop e.mark).map (·.1)) n r
  | none => true

theorem storesSettled_of_settles {n : ℕ} {c : State F} {ops : List (Op F)}
    (ok : every (settles n) c ops = true) : StoresSettled c ops :=
  of_every (P := fun c op => ∀ x, op.stores = some x → Settled c x)
    (fun c op now x stores r value w reaches e mem record above eq => by
      rw [settles, stores, Option.bind_some, show c.value x = some r from value] at now
      exact unrecorded_of_clear reaches rfl (List.all_eq_true.1 now e mem)
        (List.mem_map.2 ⟨record, above, eq⟩)) ok

theorem unwritten_of_every {c : State F} {ops : List (Op F)} {w : ℕ} {undone : Bool}
    (ok : every (fun c op => decide (written c op ≠ some (w, undone))) c ops = true) :
    Unwritten c ops w undone :=
  of_every (P := fun c op => written c op ≠ some (w, undone)) (fun _ _ => of_decide_eq_true) ok

/-- Of two free variables the operation binds the newer to the older. -/
def downward (c : State F) : Op F → Bool
  | .bind x y => match c.value x, c.value y with
    | some (.var v), some (.var w) => decide (w ≤ v)
    | _, _ => true
  | .assign _ x i y => match c.value x with
    | some (.located _ cells) => match cells[i]? with
      | some w => match content c w y with
        | some (.var v) => decide (v < w)
        | _ => true
      | none => true
    | _ => true
  | _ => true

theorem newerToOlder_of_downward (c : State F) (op : Op F) (ok : downward c op = true) :
    NewerToOlder c op := by
  cases op with
  | bind x y =>
    intro v w at_x at_y
    simpa [downward, at_x, at_y] using ok
  | assign undone x i y =>
    intro f cells w v at_x at_i found
    simpa [downward, at_x, at_i, found] using ok
  | _ => trivial

/-- Following ends all through a program that binds the newer variable to the older. -/
theorem followingEnds_of_downward {ops : List (Op F)} (ok : every downward {} ops = true) :
    FollowingEnds {} ops :=
  followingEnds_of_newerToOlder ops (of_every newerToOlder_of_downward ok)

theorem ends_of_downward {ops : List (Op F)} (ok : every downward {} ops = true) :
    Ends (after {} ops) := followingEnds_of_downward ok ops (List.prefix_refl ops)

/-! ## The states on the way -/

/-- `P` holds of every state that the program passes, the first and the last too. -/
def Along (P : State F → Prop) : State F → List (Op F) → Prop
  | c, [] => P c
  | c, op :: ops => P c ∧ Along P (step c op).1 ops

theorem Along.at_prefix {P : State F → Prop} {c : State F} {ops first last : List (Op F)}
    (along : Along P c ops) (split : ops = first ++ last) : P (after c first) := by
  subst split
  induction first generalizing c with
  | nil => cases last with
    | nil => exact along
    | cons => exact along.1
  | cons op first ih => exact ih along.2

theorem stays_of_along {c : State F} {ops : List (Op F)}
    (along : Along (fun d => (c.choice :: c.live) <:+ d.live) (step c .save).1 ops) :
    Stays c ops :=
  fun _ _ split => along.at_prefix split

/-! ## What SWI-Prolog answers

Each case is a Prolog goal with the answer of SWI-Prolog 10.1.21, and the same program here:
`setarg/3` is an assignment that a retry undoes, `nb_setarg/3` one that lasts, `fail` a retry. Where
the argument is a free variable, `setarg/3` binds it (`setarg_free`). -/

/-- The program runs without a miss, stores for good only what is settled, and then answers the
questions like this. -/
structure Answers (program questions : List (Op F)) (answers : List (Out F)) : Prop where
  runs : outs {} program = List.replicate program.length .ok
  settled : StoresSettled {} program
  answers : outs (after {} program) questions = answers

theorem Answers.of_run {program questions : List (Op F)} {answers : List (Out F)}
    (runs : outs {} program = List.replicate program.length .ok)
    (settled : every (settles 9) {} program = true)
    (same : outs (after {} program) questions = answers) : Answers program questions answers :=
  ⟨runs, storesSettled_of_settles settled, same⟩

/-- A constant. -/
def const (f : F) : Op F := .build true f []

/-- `A = count(0)`: register 1. -/
def count0 : List (Op String) := [const "0", .build true "count" [some 0]]

/-- `A = count(X)` where `X` is new: registers 1 and 0. The variable is the argument itself. -/
def countX : List (Op String) := [.build true "count" [none]]

/-- `A = count(0), ( setarg(1,A,1), setarg(1,A,0), nb_setarg(1,A,5), fail ; true )`:
`A = count(0)`. -/
theorem record_kept : Answers
    (count0 ++ [.save, const "1", .assign true 1 0 (some 2), const "0", .assign true 1 0 (some 3),
      const "5", .assign false 1 0 (some 4), .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "0" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), ( nb_setarg(1,A,5), fail ; true )`: `A = count(5)`. -/
theorem no_record : Answers
    (count0 ++ [.save, const "5", .assign false 1 0 (some 2), .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), ( ( setarg(1,A,1), fail ; true ), nb_setarg(1,A,5), fail ; true )`:
`A = count(5)`. The record of the inner alternative is gone when the outer one is retried. -/
theorem inner_record : Answers
    (count0 ++ [.save, .save, const "1", .assign true 1 0 (some 2), .retry, const "5",
      .assign false 1 0 (some 2), .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), ( member(X,[1,2]), nb_setarg(1,A,X), setarg(1,A,9), fail ; true )`:
`A = count(2)`. -/
theorem two_readers : Answers
    (count0 ++ [.save, .save, const "1", .assign false 1 0 (some 2), const "9",
      .assign true 1 0 (some 3), .retry, const "2", .assign false 1 0 (some 2), const "9",
      .assign true 1 0 (some 3), .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "2" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(X), ( X = 1, nb_setarg(1,A,2), fail ; true )`: `A = count(X)`. The binding left a
record of the argument. -/
theorem bound_since : Answers
    (countX ++ [.save, const "1", .bind 0 2, const "2", .assign false 1 0 (some 3), .retry])
    [.look 1, .arg 1 0, .same 2 0, .look 0] [.term "count" 1, .ok, .ok, .free] :=
  .of_run rfl rfl rfl

/-- `A = count(X), X = 1, ( nb_setarg(1,A,2), fail ; true )`: `A = count(2), X = 2`. The variable
is the argument, so it follows the assignment. -/
theorem bound_before : Answers
    (countX ++ [const "1", .bind 0 2, .save, const "2", .assign false 1 0 (some 3), .retry])
    [.look 1, .arg 1 0, .look 3, .look 0]
    [.term "count" 1, .ok, .term "2" 0, .term "2" 0] :=
  .of_run rfl rfl rfl

/-- With the fact `mk(count(0))`: `mk(A), mk(B), nb_setarg(1,A,5)`: `A = count(5), B = count(0)`. -/
theorem two_calls : Answers
    (count0 ++ [.build true "count" [some 0], const "5", .assign false 1 0 (some 3)])
    [.look 1, .arg 1 0, .look 4, .look 2, .arg 2 0, .look 5]
    [.term "count" 1, .ok, .term "5" 0, .term "count" 1, .ok, .term "0" 0] :=
  .of_run rfl rfl rfl

/-- `mk(A), B = A, mk(C), nb_setarg(1,A,5), nb_setarg(1,C,5)`: `same_term(A,B)` holds, and
`same_term(A,C)` does not, though `A` and `C` are both `count(5)`. -/
theorem equal_not_one : Answers
    (count0 ++ [.put 0 1, .get 0, .build true "count" [some 0], const "5",
      .assign false 1 0 (some 4), .assign false 3 0 (some 4)])
    [.same 1 2, .same 1 3, .arg 2 0, .look 5, .arg 3 0, .look 6]
    [.ok, .no, .ok, .term "5" 0, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), nb_setarg(1,A,f(Y)), Y = 7`: `A = count(f(_)), Y = 7`. The value does not contain
the old one, so it is copied. -/
theorem copy : Answers
    (count0 ++ [.fresh, .fresh, .build true "f" [some 3], .assign false 1 0 (some 4), const "7",
      .bind 2 5])
    [.arg 1 0, .look 6, .arg 6 0, .look 7, .look 2] [.ok, .term "f" 1, .ok, .free, .term "7" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), nb_linkarg(1,A,f(Y)), Y = 7`: `A = count(f(7)), Y = 7`. -/
theorem link : Answers
    (count0 ++ [.fresh, .build true "f" [some 2], .assign false 1 0 (some 3), const "7", .bind 2 4])
    [.arg 1 0, .look 5, .arg 5 0, .look 6, .look 2]
    [.ok, .term "f" 1, .ok, .term "7" 0, .term "7" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), Y = _, ( nb_linkarg(1,A,f(Y)), Y = 7, fail ; true )`: `A = count(f(Y))`, and `Y`
is free. -/
theorem link_undone : Answers
    (count0 ++ [.fresh, .save, .build true "f" [some 2], .assign false 1 0 (some 3), const "7",
      .bind 2 4, .retry])
    [.arg 1 0, .look 3, .arg 3 0, .same 4 2, .look 2] [.ok, .term "f" 1, .ok, .ok, .free] :=
  .of_run rfl rfl rfl

/-- `A = r(s(0)), arg(1,A,S), ( nb_setarg(1,S,9), fail ; true )`: `A = r(s(9)), S = s(9)`. -/
theorem nested : Answers
    [const "0", .build true "s" [some 0], .build true "r" [some 1], .arg 2 0, .save, const "9",
      .assign false 3 0 (some 4), .retry]
    [.look 2, .arg 2 0, .look 4, .arg 4 0, .look 5, .look 3, .arg 3 0, .look 6]
    [.term "r" 1, .ok, .term "s" 1, .ok, .term "9" 0, .term "s" 1, .ok, .term "9" 0] :=
  .of_run rfl rfl rfl

/-- `A = r(s(0)), arg(1,A,S), nb_setarg(1,A,t), nb_setarg(1,S,9)`: `A = r(t), S = s(9)`. -/
theorem replaced : Answers
    [const "0", .build true "s" [some 0], .build true "r" [some 1], .arg 2 0, const "t",
      .assign false 2 0 (some 4), const "9", .assign false 3 0 (some 5)]
    [.look 2, .arg 2 0, .look 6, .look 3, .arg 3 0, .look 7]
    [.term "r" 1, .ok, .term "t" 0, .term "s" 1, .ok, .term "9" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), catch(( setarg(1,A,1), nb_setarg(1,A,2), throw(x) ), x, true)`: `A = count(0)`.
The ball is kept where the retry leaves it alone. -/
theorem thrown : Answers
    (count0 ++ [.save, const "1", .assign true 1 0 (some 2), const "2", .assign false 1 0 (some 3),
      const "x", .put 0 4, .cut 0, .retry])
    [.look 1, .arg 1 0, .look 2, .get 0, .look 3]
    [.term "count" 1, .ok, .term "0" 0, .ok, .term "x" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), findall(N, ( member(_,[a,b]), arg(1,A,N), M is N+1, setarg(1,A,M) ), L)`:
`A = count(0), L = [0,0]`. The answers are kept where the retry leaves them alone. -/
theorem collected : Answers
    (count0 ++ [.save, .arg 1 0, .put 1 2, const "1", .assign true 1 0 (some 3), .retry, .save,
      .arg 1 0, .put 2 2, const "1", .assign true 1 0 (some 3), .retry])
    [.look 1, .arg 1 0, .look 2, .get 1, .look 3, .get 2, .look 4]
    [.term "count" 1, .ok, .term "0" 0, .ok, .term "0" 0, .ok, .term "0" 0] :=
  .of_run rfl rfl rfl

/-- `nb_setval(g,0), ( b_setval(g,1), nb_setval(g,5), fail ; nb_getval(g,V) )`: `V = 5`. A global
variable is a kept term with one argument. -/
theorem global_nb : Answers
    [const "0", .build true "$val" [some 0], .put 0 1, .save, .get 0, const "1",
      .assign true 2 0 (some 3), const "5", .build true "$val" [some 4], .put 0 5, .retry]
    [.get 0, .arg 2 0, .look 3] [.ok, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `nb_setval(g,1), ( b_setval(g,2), fail ; nb_getval(g,V) )`: `V = 1`. -/
theorem global_b : Answers
    [const "1", .build true "$val" [some 0], .put 0 1, .save, .get 0, const "2",
      .assign true 2 0 (some 3), .retry]
    [.get 0, .arg 2 0, .look 3] [.ok, .ok, .term "1" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(X), arg(1,A,V), nb_setarg(1,A,5)`: `X = 5, V = 5`. -/
theorem read_before : Answers
    (countX ++ [.arg 1 0, const "5", .assign false 1 0 (some 3)])
    [.look 0, .look 2] [.term "5" 0, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `A = box(X), B = box(X), nb_setarg(1,B,5)`: `A = box(X), B = box(5)`, and `X` is free. -/
theorem second_term : Answers
    (countX ++ [.build true "count" [some 0], const "5", .assign false 2 0 (some 3)])
    [.arg 1 0, .same 4 0, .arg 2 0, .look 5, .look 0] [.ok, .ok, .ok, .term "5" 0, .free] :=
  .of_run rfl rfl rfl

/-- `A = box(X), B = box(X), nb_setarg(1,A,5)`: `A = box(5), B = box(5), X = 5`. -/
theorem first_term : Answers
    (countX ++ [.build true "count" [some 0], const "5", .assign false 1 0 (some 3)])
    [.arg 1 0, .look 4, .arg 2 0, .look 5, .look 0]
    [.ok, .term "5" 0, .ok, .term "5" 0, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `X = 3, A = box(X), nb_setarg(1,A,5)`, where `X` is older: `A = box(5), X = 3`. -/
theorem bound_first : Answers
    [.fresh, const "3", .bind 0 1, .build true "box" [some 0], const "5",
      .assign false 2 0 (some 3)]
    [.arg 2 0, .look 4, .look 0] [.ok, .term "5" 0, .term "3" 0] :=
  .of_run rfl rfl rfl

/-- `C = count(0), D = d(C,C), nb_setarg(1,C,5)`: `D = d(count(5),count(5))`. -/
theorem shared_term : Answers
    (count0 ++ [.build true "d" [some 1, some 1], const "5", .assign false 1 0 (some 3)])
    [.arg 2 0, .arg 4 0, .look 5, .arg 2 1, .arg 6 0, .look 7]
    [.ok, .ok, .term "5" 0, .ok, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(X), ( X = 1, nb_setarg(1,A,2), fail ; true )`: `X` is free. The program of
`bound_since`, asked about the variable alone. -/
theorem unbound : Answers
    (countX ++ [.save, const "1", .bind 0 2, const "2", .assign false 1 0 (some 3), .retry])
    [.look 0] [.free] :=
  .of_run rfl rfl rfl

/-- `A = count(0), ( nb_setarg(1,A,1), setarg(1,A,2), fail ; true )`: `A = count(1)`. -/
theorem lasting_then_undone : Answers
    (count0 ++ [.save, const "1", .assign false 1 0 (some 2), const "2", .assign true 1 0 (some 3),
      .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "1" 0] :=
  .of_run rfl rfl rfl

/-- `A = count(0), ( setarg(1,A,1), nb_setarg(1,A,2), fail ; true )`: `A = count(0)`. -/
theorem undone_then_lasting : Answers
    (count0 ++ [.save, const "1", .assign true 1 0 (some 2), const "2", .assign false 1 0 (some 3),
      .retry])
    [.look 1, .arg 1 0, .look 2] [.term "count" 1, .ok, .term "0" 0] :=
  .of_run rfl rfl rfl

/-- `A = box(X), B = box(X), setarg(1,B,5)`: `A = box(5), B = box(5), X = 5`. The argument of `B` is
a free variable, so `setarg/3` binds it; an assignment to the location in its stead leaves `X` free.
A program here asks first, and then binds or assigns. -/
theorem setarg_free :
    Answers (countX ++ [.build true "count" [some 0], const "5", .arg 2 0, .bind 4 3])
      [.arg 1 0, .look 5, .arg 2 0, .look 6, .look 0]
      [.ok, .term "5" 0, .ok, .term "5" 0, .term "5" 0] ∧
    Answers (countX ++ [.build true "count" [some 0], const "5", .assign true 2 0 (some 3)])
      [.arg 1 0, .look 4, .arg 2 0, .look 5, .look 0] [.ok, .free, .ok, .term "5" 0, .free] :=
  ⟨.of_run rfl rfl rfl, .of_run rfl rfl rfl⟩

/-- `A = count(0), new(X), ( setarg(1,A,X), fail ; true )`, where `X` is newer than the argument.
The program frees the argument and binds `X` to it. After the retry `X` is free again, as the manual
of SWI-Prolog says. **SWI-Prolog 10.1.21 itself leaves `X = 0`**, because it keeps no record of the
reference from `X`. -/
theorem undone_newer :
    outs {} (count0 ++ [.fresh, .save, .assign true 1 0 none, .arg 1 0, .bind 2 3, .same 2 3,
      .retry, .look 2, .arg 1 0, .look 3]) =
        List.replicate 9 .ok ++ [.free, .ok, .term "0" 0] := rfl

/-- `A = f(0), ( setarg(1,A,A), arg(1,A,B), arg(1,B,C), fail ; arg(1,A,N) )`: `C = f(_)` where the
term contains itself, and `N = 0`. -/
theorem own_argument : Answers
    [const "0", .build true "f" [some 0], .save, .assign true 1 0 (some 1)]
    [.arg 1 0, .arg 2 0, .look 3, .retry, .arg 1 0, .look 2]
    [.ok, .ok, .term "f" 1, .ok, .ok, .term "0" 0] :=
  .of_run rfl rfl rfl

/-- `A = f(X), B = g(Y)`: registers 1 and 3, the variables in 0 and 2. -/
def twoFree : List (Op String) := [.build true "f" [none], .build true "g" [none]]

/-- **Of two free variables the newer refers to the older.** `A = f(X), B = g(Y), X = Y` and then
`nb_setarg(1,A,5)`: `A = f(5), B = g(5)`; or `nb_setarg(1,B,5)`: `A = f(X), B = g(5)`. The answers
are the same for `Y = X`. If `X` referred to `Y`, the first of the two would leave `B = g(Y)`. -/
theorem newer_to_older :
    Answers (twoFree ++ [.bind 2 0, const "5", .assign false 1 0 (some 4)])
      [.arg 1 0, .look 5, .arg 3 0, .look 6] [.ok, .term "5" 0, .ok, .term "5" 0] ∧
    Answers (twoFree ++ [.bind 2 0, const "5", .assign false 3 0 (some 4)])
      [.arg 1 0, .look 5, .arg 3 0, .look 6] [.ok, .free, .ok, .term "5" 0] ∧
    outs (after {} (twoFree ++ [.bind 0 2, const "5", .assign false 1 0 (some 4)]))
      [.arg 1 0, .look 5, .arg 3 0, .look 6] = [.ok, .term "5" 0, .ok, .free] :=
  ⟨.of_run rfl rfl rfl, .of_run rfl rfl rfl, rfl⟩

/-! ### A newer free variable that is stored for good -/

/-- `T = f(0)` and a new `X`: registers 1 and 2. -/
def newerFree : List (Op String) := [const "0", .build true "f" [some 0], .fresh]

/-- The same, where `X` is the argument of a term of its own, which is in register 3. -/
def newerArgument : List (Op String) :=
  [const "0", .build true "f" [some 0], .build true "v" [none]]

/-- Free the argument of `T`, read it, and make `X` refer to it, all for good. -/
def referToArgument : List (Op String) :=
  [.assign false 1 0 none, .arg 1 0, .assign false 3 0 (some 4)]

/-- **A newer free variable that is stored for good.** After
`T = f(0), new(X), nb_setarg(1,T,X), nb_setarg(1,T,5)`, SWI-Prolog 10.1.21 has `X = 5`: it makes `X`
refer to the argument, for good. The assignment here stores a reference to `X`, and `X` stays free.
SWI-Prolog's answer is that of an `X` that is the argument of a term of its own. -/
theorem lasting_newer :
    Answers (newerFree ++ [.assign false 1 0 (some 2), const "5", .assign false 1 0 (some 3)])
      [.look 2, .arg 1 0, .look 4] [.free, .ok, .term "5" 0] ∧
    Answers (newerArgument ++ referToArgument ++ [const "5", .assign false 1 0 (some 5)])
      [.look 2, .arg 1 0, .look 6] [.term "5" 0, .ok, .term "5" 0] :=
  ⟨.of_run rfl rfl rfl, .of_run rfl rfl rfl⟩

/-- `T = f(0), new(X), ( nb_setarg(1,T,X), fail ; true ), nb_setarg(1,T,5)`: the same over a
retry. -/
theorem lasting_newer_retried :
    Answers (newerFree ++ [.save, .assign false 1 0 (some 2), .retry, const "5",
        .assign false 1 0 (some 3)])
      [.look 2, .arg 1 0, .look 4] [.free, .ok, .term "5" 0] ∧
    Answers (newerArgument ++ .save :: referToArgument ++ [.retry, const "5",
        .assign false 1 0 (some 4)])
      [.look 2, .arg 1 0, .look 5] [.term "5" 0, .ok, .term "5" 0] :=
  ⟨.of_run rfl rfl rfl, .of_run rfl rfl rfl⟩

/-- **To bind a plain `X` to the argument is not enough**: the retry takes the binding back, and `X`
is free again. -/
theorem binding_is_undone :
    Answers (newerFree ++ [.save, .assign false 1 0 none, .arg 1 0, .bind 2 3, .retry, const "5",
        .assign false 1 0 (some 3)])
      [.look 2, .arg 1 0, .look 4] [.free, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- **Only the second way keeps to the rule of `following_ends`.** A reference to `X` in the
argument goes from an older variable to a newer one. -/
theorem lasting_newer_rule :
    ¬ NewerToOlder (after {} newerFree) (.assign false 1 0 (some 2)) ∧
    ∀ first op rest, newerArgument ++ referToArgument = first ++ op :: rest →
      NewerToOlder (after {} first) op :=
  ⟨fun down => absurd (down "f" [0] 0 1 rfl rfl rfl) (by decide),
    of_every newerToOlder_of_downward rfl⟩

/-! ### The first content of a new variable -/

/-- `T = t(0)` and a new `V`: registers 1 and 2. -/
def olderFree : List (Op String) := [const "0", .build true "t" [some 0], .fresh]

/-- `T = t(0), new(V), ( nb_linkarg(1,T,f(V)), fail ; true ), V = 5`: `T = t(f(5))`. The new term
that is stored for good mentions `V`, which is older than the alternative. -/
def linkOlder : List (Op String) :=
  olderFree ++ [.save, .build true "f" [some 2], .assign false 1 0 (some 3), .retry, const "5",
    .bind 2 3]

/-- **A term that is linked for good keeps its older variables**, over the retry as well. -/
theorem older_variable :
    Answers linkOlder [.arg 1 0, .look 4, .arg 4 0, .look 5] [.ok, .term "f" 1, .ok, .term "5" 0] :=
  .of_run rfl rfl rfl

/-- And following variables ends, since the program keeps to the rule of `following_ends`. Before the
retry it ends for the computation and for the alternative. -/
theorem older_variable_ends : ∀ a ∈ readers (after {} (linkOlder.take 6)), ∀ r,
    ∃ l t, Leads a.1.heap.store r l t :=
  following_ends _ (of_every newerToOlder_of_downward rfl)

/-- **The first content of a new variable must not be written as a binding with a record.** The new
argument of `f`, in register 3, is bound to `V` here. The retry takes this content back, though the
term is stored for good, and the argument is another variable than `V`. What was stored is not
settled. -/
theorem first_content_recorded :
    let bound := olderFree ++ [.save, .build true "f" [none], .bind 3 2, .assign false 1 0 (some 4)]
    outs {} (bound ++ [.retry, const "5", .bind 2 3, .arg 1 0, .look 4, .arg 4 0, .look 5]) =
      List.replicate 11 .ok ++ [.term "f" 1, .ok, .free] ∧
    ¬ StoresSettled {} bound :=
  ⟨rfl, fun settled => settled (olderFree ++ [.save, .build true "f" [none], .bind 3 2]) _ [] rfl 4
    rfl _ rfl 2 (.cell (.head _) .here) _ (.head _) _ (.head _) rfl⟩

/-! ## What a retry finds in a variable -/

/-- `A = count(0), ( setarg(1,A,1), fail ; true )` and the same with `nb_setarg/3`: the argument is
what it was at the save, or what it was before the retry. -/
theorem writes_at_retry :
    let c := after {} (count0 ++ [const "1"])
    (after c (.save :: [.assign true 1 0 (some 2)] ++ [.retry])).heap.store 0 = c.heap.store 0 ∧
    (after c (.save :: [.assign false 1 0 (some 2)] ++ [.retry])).heap.store 0 =
      (after c (.save :: [.assign false 1 0 (some 2)])).heap.store 0 :=
  ⟨undone_writes _ _ 0 Nat.zero_lt_one
      (stays_of_along ⟨List.suffix_refl _, List.suffix_refl _⟩) rfl (unwritten_of_every rfl),
    lasting_writes _ _ 0 rfl (unwritten_of_every rfl)⟩

/-- **`undone_writes` needs all it asks for.** Each time one hypothesis fails and the others hold:
the variable was not there at the save; the alternative was retried and a like one was saved; a
newer one is retried in its stead; an assignment lasts. -/
theorem undone_writes_hypotheses :
    (∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      ¬ w < c.next ∧ Stays c ops ∧ Newest c ops ∧ Unwritten (step c .save).1 ops w false ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠ c.heap.store w) ∧
    (∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      w < c.next ∧ ¬ Stays c ops ∧ Newest c ops ∧ Unwritten (step c .save).1 ops w false ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠ c.heap.store w) ∧
    (∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      w < c.next ∧ Stays c ops ∧ ¬ Newest c ops ∧ Unwritten (step c .save).1 ops w false ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠ c.heap.store w) ∧
    ∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      w < c.next ∧ Stays c ops ∧ Newest c ops ∧ ¬ Unwritten (step c .save).1 ops w false ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠ c.heap.store w := by
  have two : some (Ref.located "2" [] : Ref String) ≠ some (.located "1" []) := by simp
  have one : some (Ref.located "1" [] : Ref String) ≠ some (.located "0" []) := by simp
  refine ⟨⟨[const "0"], [.build true "count" [some 0]], 0, Nat.lt_irrefl 0,
      stays_of_along ⟨List.suffix_refl _, List.suffix_refl _⟩, rfl, unwritten_of_every rfl, nofun⟩,
    ⟨count0 ++ [const "1", const "2", .save, .assign true 1 0 (some 2)],
      [.retry, .retry, .save, .assign true 1 0 (some 3), .save], 0, Nat.zero_lt_one,
      fun stays => absurd (stays [.retry, .retry] _ rfl).length_le (by decide), rfl,
      unwritten_of_every rfl, two⟩,
    ⟨count0 ++ [const "1"], [.assign true 1 0 (some 2), .save], 0, Nat.zero_lt_one,
      stays_of_along ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_cons _ _⟩,
      fun newest => absurd (congrArg List.length newest) (by decide), unwritten_of_every rfl, one⟩,
    ⟨count0 ++ [const "1"], [.assign false 1 0 (some 2)], 0, Nat.zero_lt_one,
      stays_of_along ⟨List.suffix_refl _, List.suffix_refl _⟩, rfl,
      fun unwritten => unwritten [] _ [] rfl rfl, one⟩⟩

/-- **`lasting_writes` needs what it asks for**: a cut discards the alternative, so that an older
one is retried; an assignment is undone. -/
theorem lasting_writes_hypotheses :
    (∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      ¬ Newest c ops ∧ Unwritten (step c .save).1 ops w true ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠ (after c (.save :: ops)).heap.store w) ∧
    ∃ (before ops : List (Op String)) (w : ℕ), let c := after {} before
      Newest c ops ∧ ¬ Unwritten (step c .save).1 ops w true ∧
      (after c (.save :: ops ++ [.retry])).heap.store w ≠
        (after c (.save :: ops)).heap.store w := by
  have one : some (Ref.located "0" [] : Ref String) ≠ some (.located "1" []) := by simp
  exact ⟨⟨count0 ++ [const "1", .save, .assign true 1 0 (some 2)], [.cut 1], 0,
      fun newest => absurd (congrArg List.length newest) (by decide), unwritten_of_every rfl, one⟩,
    ⟨count0 ++ [const "1"], [.assign true 1 0 (some 2)], 0, rfl,
      fun unwritten => unwritten [] _ [] rfl rfl, one⟩⟩

/-! ## A cycle of variables -/

/-- The first argument of `box(X,Y)` is made to refer to the second. An alternative is saved, the
first argument is freed, the second is made to refer to it for good, and the alternative is
retried. -/
def cyclic : List (Op String) :=
  [.build true "box" [none, none], .assign true 2 0 (some 1), .save, .assign true 2 0 none,
    .assign false 2 1 (some 0), .retry]

/-- **`following_ends` needs its hypothesis.** The second operation makes an older variable refer to
a newer one. The retry gives the first argument its reference to the second back, the second keeps
its reference to the first, and following either never ends. -/
theorem cycle_of_older_to_newer :
    ¬ NewerToOlder (after {} (cyclic.take 1)) (.assign true 2 0 (some 1)) ∧
    .var 0 ∈ (after {} cyclic).regs ∧
    ¬ ∃ l t, Leads (after {} cyclic).heap.store (.var 0) l t := by
  have zero : (after {} cyclic).heap.store 0 = some (.var 1) := rfl
  have one : (after {} cyclic).heap.store 1 = some (.var 0) := rfl
  refine ⟨fun down => absurd (down "box" [0, 1] 0 1 rfl rfl rfl) (by decide), .head _, ?_⟩
  rintro ⟨l, t, path⟩
  have once := path.nodup
  cases path with
  | free free => exact absurd (zero.symm.trans free) nofun
  | bound found path =>
    obtain rfl := Option.some.inj (zero.symm.trans found)
    cases path with
    | free free => exact absurd (one.symm.trans free) nofun
    | bound found path =>
      obtain rfl := Option.some.inj (one.symm.trans found)
      cases path with
      | free free => exact absurd (zero.symm.trans free) nofun
      | bound _ _ => simp at once

/-! ## What a test said at the save -/

/-- `p(f(a,count(0)))`: the first argument is no location, and the counter is inside one. Registers:
0 `a`, 1 `0`, 2 `count(0)`, 3 `f(a,count(0))`. -/
def called : List (Op String) :=
  [.build false "a" [], const "0", .build true "count" [some 1], .build false "f" [some 0, some 2]]

/-- The first clause assigns the counter for good, and fails. -/
def branch : List (Op String) := [const "9", .assign false 2 0 (some 4)]

/-- The test of the first argument of `f` meets no location. -/
def testOutside : List (Op String) := [.look 3, .arg 3 0, .look 4]

/-- The test of the counter does. -/
def testInside : List (Op String) := [.arg 3 1, .look 4, .arg 4 0, .look 5]

theorem meetsNone_of_leads {c : State F} {r t : Ref F} {l : List ℕ}
    (path : Leads c.heap.store r l t) (none_met : ∀ v ∈ l, c.location v = false)
    (last : ∀ v, t = .var v → c.location v = false) : MeetsNone c r := fun l' t' path' => by
  obtain ⟨rfl, rfl⟩ := path.unique path'
  exact ⟨none_met, last⟩

/-- **What was read inside a location at the save can be stale at the retry, and what was read
outside is not.** With the clauses `p(f(a,C),one) :- nb_setarg(1,C,9), fail.` and
`p(f(a,C),two(N)) :- arg(1,C,N).` the goal `C = count(0), p(f(a,C),R)` has the answer
`R = two(9)`. The test of `f(a,_)` may be made once for both clauses, a test of the counter may
not. -/
theorem stale_inside :
    let c := after {} called
    let d := after c (.save :: branch ++ [.retry])
    outs c testOutside = [.term "f" 2, .ok, .term "a" 0] ∧
    outs d testOutside = [.term "f" 2, .ok, .term "a" 0] ∧
    outs c testInside = [.ok, .term "count" 1, .ok, .term "0" 0] ∧
    outs d testInside = [.ok, .term "count" 1, .ok, .term "9" 0] ∧
    AllOutside c testOutside ∧ ¬ AllOutside c testInside := by
  have same := saved_tests (AllLocated.empty.after called) (ends_of_downward rfl) branch
    (stays := stays_of_along ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩)
    (newest := rfl)
  have shared : ∀ (c : State String) (f : String) (args : List (Ref String)),
      MeetsNone c (.shared f args) := fun c f args => meetsNone_of_leads .shared nofun nofun
  have outside : AllOutside (after {} called) testOutside := by
    refine ⟨fun r at_x => ?_, fun r at_x => ⟨?_, ?_, fun f args s eq at_i => ?_⟩, fun r at_x => ?_,
      trivial⟩
    · obtain rfl := Option.some.inj at_x
      exact shared _ _ _
    · obtain rfl := Option.some.inj at_x
      exact shared _ _ _
    · obtain rfl := Option.some.inj at_x
      exact nofun
    · obtain rfl := Option.some.inj at_x
      obtain ⟨rfl, rfl⟩ := Ref.shared.inj eq
      obtain rfl := Option.some.inj at_i
      exact shared _ _ _
    · obtain rfl := Option.some.inj at_x
      exact shared _ _ _
  exact ⟨rfl, same testOutside outside, rfl, rfl, outside,
    fun inside => absurd (same testInside inside) (by decide)⟩

/-! ### What `saved_tests` asks for

Each time one hypothesis fails and the others hold. That the test must meet no location is
`stale_inside`. -/

/-- The test says something else at the retry than at the save. -/
def Stale (c : State F) (ops tests : List (Op F)) : Prop :=
  outs (after c (.save :: ops ++ [.retry])) tests ≠ outs c tests

/-- A state that no program makes holds a variable that is not allocated. The branch allocates it,
and the retry leaves it its content. -/
theorem stale_unallocated : ∃ (c : State String) (ops tests : List (Op String)),
    ¬ AllLocated c ∧ Ends c ∧ Stays c ops ∧ Newest c ops ∧ AllOutside c tests ∧
      Stale c ops tests := by
  refine ⟨{regs := [.var 0, .located "1" []]}, [.build true "f" [some 1]], [.look 0],
    fun all => ?_, fun r _ => ?_, stays_of_along ⟨List.suffix_refl _, List.suffix_refl _⟩, rfl,
    ⟨fun r at_x => ?_, trivial⟩, ?_⟩
  · cases all.regs (.var 0) (.head _) with
    | var lt => exact absurd lt (Nat.lt_irrefl 0)
  · cases r with
    | var v => exact ⟨[], _, .free rfl⟩
    | shared f args => exact ⟨[], _, .shared⟩
    | located f cells => exact ⟨[], _, .located⟩
  · obtain rfl := Option.some.inj at_x
    exact meetsNone_of_leads (.free rfl) nofun fun _ _ => rfl
  · show ([.term "1" 0] : List (Out String)) ≠ [.free]
    decide

/-- Two variables that refer to each other. -/
def circle : State String :=
  {next := 2, heap := ⟨fun v => some (.var (1 - v)), []⟩, regs := [.var 0, .var 1]}

/-- Where following does not end, how far it goes depends on how many variables there are. -/
theorem stale_in_circle : ∃ (c : State String) (ops tests : List (Op String)),
    AllLocated c ∧ ¬ Ends c ∧ Stays c ops ∧ Newest c ops ∧ AllOutside c tests ∧
      Stale c ops tests := by
  have endless : ∀ l v t, ¬ Leads circle.heap.store (.var v) l t := by
    intro l
    induction l with
    | nil => intro v t path; cases path with | free free => cases free
    | cons w l ih =>
      intro v t path
      cases path with
      | bound found path => cases found; exact ih _ t path
  have allocated : ∀ v < 2, circle.Named (.var v) := fun v lt => .var lt
  have regs : ∀ r ∈ circle.regs, circle.Named r ∧ MeetsNone circle r := by
    refine List.forall_mem_cons.2 ⟨⟨allocated 0 (by decide), fun l t path => ?_⟩,
      List.forall_mem_singleton.2 ⟨allocated 1 (by decide), fun l t path => ?_⟩⟩
    · exact (endless l 0 t path).elim
    · exact (endless l 1 t path).elim
  refine ⟨circle, [.fresh], [.older 0 1],
    ⟨⟨⟨fun _ => id, fun v r lt found => ?_, fun r mem => (regs r mem).1, nofun⟩, nofun⟩, nofun⟩,
    fun ends => ?_, stays_of_along ⟨List.suffix_refl _, List.suffix_refl _⟩, rfl,
    ⟨⟨fun r at_x => (regs r (List.mem_of_getElem? at_x)).2,
      fun r at_x => (regs r (List.mem_of_getElem? at_x)).2⟩, trivial⟩, ?_⟩
  · obtain rfl := Option.some.inj found
    exact allocated _ (Nat.lt_succ_of_le (Nat.sub_le 1 v))
  · obtain ⟨l, t, path⟩ := ends (.var 0) (.inl ⟨.var 0, .head _, .here⟩)
    exact endless l 0 t path
  · show ([.no] : List (Out String)) ≠ [.ok]
    decide

/-- The alternative was retried, and a like one was saved in its stead. -/
theorem stale_second_save : ∃ (c : State String) (ops tests : List (Op String)),
    AllLocated c ∧ Ends c ∧ ¬ Stays c ops ∧ Newest c ops ∧ AllOutside c tests ∧
      Stale c ops tests := by
  refine ⟨after {} [.fresh, const "1", const "2", .save, .bind 0 1],
    [.retry, .retry, .save, .bind 0 2, .save], [.look 0], AllLocated.empty.after _,
    ends_of_downward rfl,
    fun stays => absurd (stays [.retry, .retry] _ rfl).length_le (by decide), rfl,
    ⟨fun r at_x => ?_, trivial⟩, ?_⟩
  · obtain rfl := Option.some.inj at_x
    refine meetsNone_of_leads (.bound (v := 0) (r := .located "1" []) rfl .located)
      (fun v mem => ?_) nofun
    rw [List.mem_singleton.1 mem]
    rfl
  · show ([.term "2" 0] : List (Out String)) ≠ [.term "1" 0]
    decide

/-- A newer alternative is retried in its stead. -/
theorem stale_newer_retried : ∃ (c : State String) (ops tests : List (Op String)),
    AllLocated c ∧ Ends c ∧ Stays c ops ∧ ¬ Newest c ops ∧ AllOutside c tests ∧
      Stale c ops tests := by
  refine ⟨after {} [.fresh, const "1"], [.bind 0 1, .save], [.look 0], AllLocated.empty.after _,
    ends_of_downward rfl,
    stays_of_along ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_cons _ _⟩,
    fun newest => absurd (congrArg List.length newest) (by decide),
    ⟨fun r at_x => ?_, trivial⟩, ?_⟩
  · obtain rfl := Option.some.inj at_x
    exact meetsNone_of_leads (.free rfl) nofun fun v eq => by cases eq; rfl
  · show ([.term "1" 0] : List (Out String)) ≠ [.free]
    decide

end Mettapedia.Machines.AssignableArguments.Controls
