module

public import Mettapedia.Machines.AssignableArguments.PostponedLocations
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls

/-!
# Controls: terms that get their locations later

Programs that cannot tell when a term gets its locations:

* `waits_unseen`: the term `f(a,X)` is read, linked and compared, and it waits until an assignment
  under an alternative (`waits_until_assigned`). A retry takes this one back, and a later one stays.
* `compared_by_numbers`: two terms that wait are equal, and they are not one.
* `moved_while_waiting`: a collection moves a term that waits. Any program goes on as if nothing had
  happened.

What a program sees if the machine does it in another way:

* `number_too_high`: the term gets the next numbers when it gets its locations, and not when it is
  built. An alternative that knows the term does not take a change back.
* `number_too_low`: it gets a number that has become free. The retry takes back a change that has to
  stay.
* `age_shows`: such a location, when it is free again, has the wrong age.
* `bar_goes_up`: a term without variables is linked while it waits, and the bar stays.
* `bar_goes_up_at_once`: the bar goes up only when the term gets its locations.
* `every_reference`: an alternative, a variable, a kept value or a record still has the term without
  its locations.
* `filled_for_good`: the machine records that it has filled the locations, and a retry frees them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

/-! ## Nobody sees it -/

/-- The machine that waits until the first assignment, after a program. -/
def waitingAfter (ops : List (Op String)) : Postponing (String × List ℕ) :=
  ops.foldl (fun p op => (p.lazily op).1) {rule := swi.postponed Prod.snd Prod.fst}

/-- `T = f(a,X), arg(1,T,A), nb_linkval(k,T), ( setarg(1,T,b), X = b, nb_getval(k,K), same_term(T,K),
arg(1,K,B), arg(2,K,C), fail ; arg(1,T,D) ), ( nb_setarg(1,T,c), fail ; nb_getval(k,L), arg(1,L,E) )`.
-/
def assignedLater : List (Op String) := [
  const "a", .build true "f" [some 0, none], .arg 2 0, .look 3, .put 0 2,
  .save, const "b", .assign true 2 0 (some 4), .bind 1 4, .get 0, .same 2 5,
  .arg 5 0, .look 6, .arg 5 1, .look 7,
  .retry, .arg 2 0, .look 4, .look 1,
  .save, const "c", .assign false 2 0 (some 5), .retry, .get 0, .arg 5 0, .look 6]

/-- **The program finds `A = a`, `B = b`, `C = b`, `D = a`, `X` free again, and `E = c`**, whether `T`
waits for its locations or not. -/
theorem waits_unseen :
    Postponing.lazyOuts {rule := swi.postponed Prod.snd Prod.fst} assignedLater =
      Late.outs {rule := swi} assignedLater ∧
    Late.outs {rule := swi} assignedLater = [.ok, .ok, .ok, .term "a" 0, .ok,
      .ok, .ok, .ok, .ok, .ok, .ok, .ok, .term "b" 0, .ok, .term "b" 0,
      .ok, .ok, .term "a" 0, .free, .ok, .ok, .ok, .ok, .ok, .ok, .term "c" 0] :=
  ⟨Postponing.lazyOuts_eq (late_follows_of_downward rfl), rfl⟩

/-- `T` waits for the numbers 0 and 1, and `X` has the second one from the start. The alternative is
open already when `T` gets its locations. -/
theorem waits_until_assigned :
    (waitingAfter (assignedLater.take 7)).regs[2]? =
      some (.shared ("f", [0, 1]) [.located ("a", []) [], .var 1]) ∧
    (waitingAfter (assignedLater.take 8)).regs[2]? = some (.located ("f", [0, 1]) [0, 1]) := ⟨rfl, rfl⟩

/-- **Terms that wait are compared by their numbers.** In `T = f(a), S = f(a)` the two terms are equal,
and `same_term(T,S)` fails. The arguments alone do not tell. -/
theorem compared_by_numbers :
    let ops := [const "a", .build true "f" [some 0], .build true "f" [some 0]]
    let p := waitingAfter ops
    p.lazyOuts [.same 1 1, .same 1 2] = [.ok, .no] ∧
    (Late.after {rule := swi} ops).outs [.same 1 1, .same 1 2] = [.ok, .no] ∧
    (step p.toState (.same 1 1)).2 = .unnamed ∧ (step p.toState (.same 1 2)).2 = .unnamed :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### A collection while a term waits -/

/-- `X, Y, T = f(a), …`, and the rest of the program mentions neither `X` nor `Y`. The term waits for
the number 2. -/
def twoAndTerm : List (Op String) := [.fresh, .fresh, const "a", .build true "f" [some 2]]

/-- The machine after a collection: the two variables have gone, and the term waits for the number
0. -/
def movedTerm : Postponing (String × List ℕ) where
  next := 1
  regs := [.shared ("0", []) [], .shared ("0", []) [], .located ("a", []) [],
    .shared ("f", [0]) [.located ("a", []) []]]
  rule := swi.postponed Prod.snd Prod.fst
  held v := if v = 0 then some (("f", [0]), .located ("a", []) []) else none

/-- This is a collection of the machine in which the term has its location. -/
theorem twoAndTerm_collected {ops : List (Op String)} (spares : Spares ((· < 2), []) ops) :
    ((waitingAfter twoAndTerm).given Prod.snd Prod.fst swi).Run ops []
      (movedTerm.given Prod.snd Prod.fst swi) ops := by
  let before := (waitingAfter twoAndTerm).given Prod.snd Prod.fst swi
  let regs : List (Ref String) := [nothing, nothing, .located "a" [], .located "f" [2]]
  have forgotten : Forgotten ((· < 2), []) before.toState {before.toState with regs := regs} :=
    .intro (live' := []) ⟨rfl, fun
      | 0 | 1 => .inr ⟨by decide, fun _ eq => Option.some.inj eq ▸ rfl⟩
      | 2 | 3 | _ + 4 => .inl rfl⟩ .nil
  have known : ∀ v, Reads {before.toState with regs := regs} (.var v) → v = 2 :=
    have constant {f : String} : (Ref.located f []).Within (· = 2) fun _ => True := .located nofun
    reads_within nofun (List.forall_mem_cons.2 ⟨.shared nofun, List.forall_mem_cons.2 ⟨.shared nofun,
      List.forall_mem_cons.2 ⟨constant, List.forall_mem_singleton.2
        (.located (List.forall_mem_singleton.2 ⟨rfl, trivial⟩))⟩⟩⟩)
      fun v r eq found => by subst eq; cases found; exact constant
  have move : JointMove {before.toState with regs := regs}
      (movedTerm.given Prod.snd Prod.fst swi).toState fun _ => 0 :=
    ⟨rfl, rfl, fun v w read read' lt =>
        (Nat.ne_of_lt lt ((known v read).trans (known w read').symm)).elim,
      fun _ _ => Nat.zero_lt_one, fun v read _ => known v read ▸ rfl, rfl, fun _ => rfl⟩
  exact .forget spares forgotten (.collect
    (JointMove.collected (m := {before with regs := regs}) move (Nat.zero_le _) rfl)
    (.of_idle rfl rfl rfl (Nat.zero_le _)) .done)

/-- **A collection may move a term that waits.** Any program that mentions neither `X` nor `Y` goes on
as if the term had had its location from the start and nothing had moved. -/
theorem moved_while_waiting (ops : List (Op String)) (spares : Spares ((· < 2), []) ops)
    (ends : Layered.Follows {rule := swi} (twoAndTerm ++ ops)) :
    [.ok, .ok, .ok, .ok] ++ movedTerm.lazyOuts ops =
      Late.outs {rule := swi} (twoAndTerm ++ ops) := by
  have fits : movedTerm.layered.Fits Prod.snd movedTerm.held := by
    have constant : (Ref.located ("a", []) []).Fits Prod.snd movedTerm.held 1 := .located nofun
    have gone : (Ref.shared ("0", []) []).Fits Prod.snd movedTerm.held 1 :=
      .shared nofun fun some => (some rfl).elim
    refine ⟨fun j _ => ?_, nofun⟩
    rw [show movedTerm.layered.reader j = movedTerm.layered.toView by cases j <;> rfl]
    refine ⟨List.forall_mem_cons.2 ⟨gone, List.forall_mem_cons.2 ⟨gone, List.forall_mem_cons.2
      ⟨constant, List.forall_mem_singleton.2 (.shared (List.forall_mem_singleton.2 constant) fun _ =>
        .cons ⟨Nat.zero_lt_one, .inl rfl⟩ .nil)⟩⟩⟩, nofun, fun v lt r found => ?_⟩
    obtain rfl := Nat.lt_one_iff.1 lt
    cases found
    exact constant
  have run : Postponing.Run Prod.snd Prod.fst swi (waitingAfter []) (twoAndTerm ++ ops)
      [.ok, .ok, .ok, .ok] movedTerm ops :=
    .step (op := .fresh) trivial <| .step (op := .fresh) trivial <|
      .step (op := .build true ("a", []) []) trivial <| .wait (t := ("f", [2])) nofun rfl <|
        .collect (twoAndTerm_collected spares) fits rfl .done
  obtain ⟨eq, ready⟩ := run.given (.empty ends)
  exact (congrArg ([.ok, .ok, .ok, .ok] ++ ·) ready.lazyOuts_eq).trans eq.symm

/-! ## Which numbers -/

/-- `T = f(a)` has its location at `w`. An alternative with the number 1 is open, and it knows `T` or
not. -/
def placedAt (w : ℕ) (known : Bool) : Late String where
  next := 2
  heap := ⟨fun v => if v = w then some (.located "a" []) else none, []⟩
  regs := [.located "a" [], .located "f" [w]]
  live := [⟨0, .located "a" [] :: if known then [.located "f" [w]] else []⟩]
  location v := v = w
  own := [1]

/-- **The next numbers are too high** when an alternative has been opened since the term was built.
`T = f(a), ( setarg(1,T,b), fail ; arg(1,T,Y) )`, and `Y` is `a`. If `T` gets the number 1 for its
location in the inner branch, and not 0, `Y` is `b`. -/
theorem number_too_high :
    let ops := [const "b", .assign true 1 0 (some 2), .retry, .arg 1 0, .look 2]
    (Late.outs {} ([const "a", .build true "f" [some 0], .save] ++ ops)).getLast? =
      some (.term "a" 0) ∧
    ((placedAt 0 true).outs ops).getLast? = some (.term "a" 0) ∧
    ((placedAt 1 true).outs ops).getLast? = some (.term "b" 0) := ⟨rfl, rfl, rfl⟩

/-- **A number that has become free may be too low**: it may lie below the number of an alternative
that is older than the term. The number 0 is of no use to anybody here. In
`( T = f(a), setarg(1,T,b), nb_linkval(k,T), fail ; nb_getval(k,K), arg(1,K,Y) )` the change comes
before the link, and `Y` is `b`. If `T` has its location at 0, `Y` is `a`. -/
theorem number_too_low :
    let ops := [const "b", .assign true 1 0 (some 2), .put 0 1, .retry, .get 0, .arg 1 0, .look 2]
    (Late.outs {next := 1} ([const "a", .save, .build true "f" [some 0]] ++ ops)).getLast? =
      some (.term "b" 0) ∧
    ((placedAt 1 false).outs ops).getLast? = some (.term "b" 0) ∧
    ((placedAt 0 false).outs ops).getLast? = some (.term "a" 0) := ⟨rfl, rfl, rfl⟩

/-- **And the order of the numbers shows.** `T = f(a)`, and then `X` is made. When `setarg(1,T,_)` has
made the location a free variable, this is older than `X`. With the next number it is younger. -/
theorem age_shows :
    let ops := [.assign true 1 0 none, .arg 1 0, .older 3 2]
    (Late.outs {} ([const "a", .build true "f" [some 0], .fresh] ++ ops)).getLast? = some .ok ∧
    (Late.outs {
      next := 3, heap := ⟨fun v => if v = 2 then some (.located "a" []) else none, []⟩
      regs := [.located "a" [], .located "f" [2], .var 1]} ops).getLast? = some .no := ⟨rfl, rfl⟩

/-! ## The bar -/

/-- **A term that waits raises the bar**, also when no variable stands in it.
`( T = f(a), nb_linkval(k,T), setarg(1,T,b), fail ; nb_getval(k,K), arg(1,K,Y) )`: the change comes
after the link, and `Y` is `a`. If the machine lets `f(a)` pass because it has no locations yet, the
retry frees the number that `T` waits for. The location has gone, and `Y` is a free variable. -/
theorem bar_goes_up :
    let ops := [const "a", .save, .build true "f" [some 0], .put 0 1, const "b",
      .assign true 1 0 (some 2), .retry, .get 0, .arg 1 0, .look 2]
    (Late.outs {} ops).getLast? = some (.term "a" 0) ∧
    (Postponing.lazyOuts {} ops).getLast? = some .free := ⟨rfl, rfl⟩

/-- **It does so at the link, and not later.**
`( T = f(a), nb_linkval(k,T), S = g(a), setarg(1,S,c), nb_linkval(l,S), fail ; nb_getval(l,L),
arg(1,L,Y) )`: the change of `S` comes before its link, and `Y` is `c`. If `T` gets its location
before this change, and the bar goes up only then, `Y` is `a`. -/
theorem bar_goes_up_at_once :
    let m : Late String := Late.after {}
      [.save, const "a", .build true "f" [some 0], .put 0 1, .build true "g" [some 0]]
    let ops := [const "c", .assign true 2 0 (some 3), .put 1 2, .retry, .get 1, .arg 0 0, .look 1]
    (m.outs ops).getLast? = some (.term "c" 0) ∧
    ({m with bar := m.next, notes := (m.heap.log.length, m.next) :: m.notes}.outs ops).getLast? =
      some (.term "a" 0) := ⟨rfl, rfl⟩

/-! ## Filling the locations -/

/-- `T = f(a), X = T, nb_linkval(k,T), S = g(T), ( setarg(1,S,b), …`. Now an alternative has the term
`T`, and so have `X`, the kept value, and the record of the change of `S`. -/
def heldByAll : List (Op String) := [const "a", .build true "f" [some 0], .fresh, .bind 2 1, .put 0 1,
  .build true "g" [some 1], .save, const "b", .assign true 3 0 (some 4)]

/-- `…, nb_setarg(1,T,b), fail ; arg(1,T,Y1), arg(1,X,Y2), nb_getval(k,K), arg(1,K,Y3), arg(1,S,U),
arg(1,U,Y4) )`: the functors of `Y1`, `Y2`, `Y3` and `Y4`. -/
def seenByAll (p : Postponing (String × List ℕ)) : List String :=
  (p.lazyOuts [.assign false 1 0 (some 4), .retry, .arg 1 0, .look 4, .arg 2 0, .look 5,
    .get 0, .arg 6 0, .look 7, .arg 3 0, .arg 8 0, .look 9]).filterMap fun
      | .term f _ => some f
      | _ => none

/-- **Every reference to the term gets the locations.** Then all four are `b`. If one of them keeps the
term as it was, there the change is lost. -/
theorem every_reference :
    let p := waitingAfter heldByAll
    let given := p.give Prod.snd fun _ => true
    seenByAll given = ["b", "b", "b", "b"] ∧
    seenByAll {given with live := p.live} = ["a", "b", "b", "b"] ∧
    seenByAll {given with heap :=
      ⟨Function.update given.heap.store 1 (p.heap.store 1), given.heap.log⟩} = ["b", "a", "b", "b"] ∧
    seenByAll {given with kept := p.kept} = ["b", "b", "a", "b"] ∧
    seenByAll {given with heap := ⟨given.heap.store, p.heap.log⟩} = ["b", "b", "b", "a"] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The locations are filled for good, without a record.** `T = f(a), ( setarg(1,T,b), fail ;
arg(1,T,Y) )`, and `Y` is `a`. If the machine fills the location in the inner branch and records that
it was free, `Y` is a free variable. -/
theorem filled_for_good :
    let p := (waitingAfter [const "a", .build true "f" [some 0], .save, const "b"]).give Prod.snd
      fun _ => true
    let ops := [.assign true 1 0 (some 2), .retry, .arg 1 0, .look 2]
    (p.lazyOuts ops).getLast? = some (.term "a" 0) ∧
    ({p with heap := ⟨p.heap.store, [⟨0, none⟩]⟩}.lazyOuts ops).getLast? = some .free := ⟨rfl, rfl⟩

end Mettapedia.Machines.AssignableArguments.Controls
