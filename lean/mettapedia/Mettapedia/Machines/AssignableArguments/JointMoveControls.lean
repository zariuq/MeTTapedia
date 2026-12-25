module

public import Mettapedia.Machines.AssignableArguments.ComparedStates
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls

/-!
# Controls: values that move together, and what programs can tell apart

**Values that move together.** Two values share a box and move to the first numbers (`joint_move`).
They may do so between two programs (`moved_in_between`), or before each of them (`first_numbers`).
After a query that is undone the machine starts from the beginning again, with what the retry has
left (`query_undone`). What goes wrong without a condition of `JointMove`:

* *Moved one by one.* Each value moves as in a joint move, but with a renaming of its own. Then a
  shared box becomes two (`moved_one_by_one`), and so does a shared free variable
  (`free_moved_one_by_one`).
* *Equal is not the same.* Two equal boxes stay two (`equal_not_same`).
* *Order.* Two free variables may not be exchanged (`order_shows`).
* *All of them.* A value that no program reads until the third query has to move with the others
  (`third_query`).
* Following variables has to end (`joint_move_in_circle`).

**The identity of a location.** What is assigned through one path can be seen through another one
although the locations differ (`seen_in_another_location`). The shared box has one location after a
joint move, and two after the values have moved one by one (`one_box_stays_one`). In the machines it
keeps its one location too, also when the values move in the middle of a query
(`one_box_in_the_machines`).

**What programs can tell apart.** Two states that differ in the order of two free variables do not
match (`exchanged_do_not_match`), and a state matches itself in one way only (`matches_itself`). A
bound variable that is not an argument is never found free and never written (`bound_is_not_found`).
It may give way to its value (`bound_gives_way`), and two of them may become one (`two_become_one`).
A cycle may close in another place if its terms have no locations (`cycle_unrolled`). The comparison
finds all this by itself. Machines whose rule goes by the functor do not tell a bound variable from
its value either (`machines_do_not_tell`). One whose rule looks at the whole term can
(`machine_tells_bound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-! ## States between two programs, and what they read -/

/-- What a program leaves for the next one. -/
def leaves (program : List (Op F)) : State F := (after {} program).ended

/-- The state with this kept value alone. -/
def keeping (c : State F) (k : ℕ) : State F :=
  {c with kept := fun j => if j = k then c.kept k else none}

section Reads

variable {c c' : State F} {S A : ℕ → Prop} {place : ℕ → ℕ} {t : Ref F}

/-- What is read is made of what two sets have, when the kept values are, and the contents of the
variables in the first set. -/
theorem within_of_reads (regs : c.regs = []) (kept : ∀ k r, c.kept k = some r → r.Within S A)
    (store : ∀ v r, S v → c.heap.store v = some r → r.Within S A) (read : Reads c t) :
    t.Within S A := by
  rcases read with ⟨r, mem, _⟩ | ⟨k, r, found, reaches⟩
  · rw [regs] at mem
    cases mem
  · exact reaches.within store (kept k r found)

/-- To see that a move is a joint one, look at a list that has all variables that are read. -/
theorem jointMove_of_list (vars : List ℕ) (live : c.live = []) (live' : c'.live = [])
    (regs : c.regs = []) (regs' : c'.regs = [])
    (kept : ∀ k r, c.kept k = some r → r.Within (· ∈ vars) (· ∈ vars))
    (store : ∀ v ∈ vars, ∀ r, c.heap.store v = some r → r.Within (· ∈ vars) (· ∈ vars))
    (order : ∀ v ∈ vars, ∀ w ∈ vars, v < w → place v < place w)
    (room : ∀ v ∈ vars, place v < c'.next)
    (moved : ∀ v ∈ vars, c'.heap.store (place v) = (c.heap.store v).map (Ref.move place))
    (moved_kept : ∀ k, c'.kept k = (c.kept k).map (Ref.move place)) : JointMove c c' place := by
  have mem {v : ℕ} (read : Reads c (.var v)) : v ∈ vars := by
    cases within_of_reads regs kept (fun v r mem => store v mem r) read with
    | var mem => exact mem
  refine ⟨live, live', fun v w read read' => order v (mem read) w (mem read'),
    fun v read => room v (mem read), fun v read _ => moved v (mem read), ?_, moved_kept⟩
  show c'.regs = c.regs.map _
  rw [regs, regs']
  rfl

/-- The same for one kept value alone. -/
theorem moves_alone {k : ℕ} {r : Ref F} (vars : List ℕ) (live : c.live = []) (live' : c'.live = [])
    (regs : c.regs = []) (regs' : c'.regs = []) (found : c.kept k = some r)
    (found' : c'.kept k = some (r.move place)) (within : r.Within (· ∈ vars) (· ∈ vars))
    (store : ∀ v ∈ vars, ∀ r, c.heap.store v = some r → r.Within (· ∈ vars) (· ∈ vars))
    (order : ∀ v ∈ vars, ∀ w ∈ vars, v < w → place v < place w)
    (room : ∀ v ∈ vars, place v < c'.next)
    (moved : ∀ v ∈ vars, c'.heap.store (place v) = (c.heap.store v).map (Ref.move place)) :
    JointMove (keeping c k) (keeping c' k) place := by
  refine jointMove_of_list vars live live' regs regs' (fun j s at_j => ?_) store order room moved
    fun j => ?_
  · have at_j : (if j = k then c.kept k else none) = some s := at_j
    split at at_j
    · exact Option.some.inj (found.symm.trans at_j) ▸ within
    · cases at_j
  · show (if j = k then c'.kept k else none) = Option.map _ (if j = k then c.kept k else none)
    by_cases here : j = k
    · rw [ite_eq_left here, ite_eq_left here, found, found']
      rfl
    · rw [ite_eq_right here, ite_eq_right here]
      rfl

end Reads

/-! ## A joint move -/

/-- `B = box(a), nb_linkval(l,left(B)), nb_linkval(r,right(B))`: two values share the box. -/
def oneBox : List (Op String) :=
  [const "a", .build true "box" [some 0], .build true "left" [some 1], .build true "right" [some 1],
    .put 0 2, .put 1 3]

/-- The same after two variables that are garbage now. -/
def oneBoxLater : List (Op String) :=
  [.fresh, .fresh, const "a", .build true "box" [some 2], .build true "left" [some 3],
    .build true "right" [some 3], .put 0 4, .put 1 5]

/-- `nb_getval(l,left(B)), nb_getval(r,right(C)), nb_linkarg(1,B,b), arg(1,C,X)`: what is `X`? -/
def assignInBox : List (Op String) :=
  [.get 0, .get 1, .arg 0 0, const "b", .assign false 2 0 (some 3), .arg 1 0, .arg 4 0, .look 5]

/-- **Both values move together to the first numbers.** The arguments of `box`, `left` and `right`
go from 2, 3 and 4 to 0, 1 and 2. So every program answers as it would have
(`JointMove.outs_eq`), and here what is assigned in the box through one value is seen through the
other. -/
theorem joint_move :
    JointMove (leaves oneBoxLater) (leaves oneBox) (· - 2) ∧
    outs (leaves oneBoxLater) assignInBox = List.replicate 7 .ok ++ [.term "b" 0] ∧
    outs (leaves oneBox) assignInBox = List.replicate 7 .ok ++ [.term "b" 0] := by
  refine ⟨jointMove_of_list [2, 3, 4] rfl rfl rfl rfl (fun k r found => ?_) ?_ (by decide)
    (by decide) ?_ fun k => ?_, rfl, rfl⟩
  · rcases k with _ | _ | k
    · cases found; exact .located (by decide)
    · cases found; exact .located (by decide)
    · cases found
  · refine List.forall_mem_cons.2 ⟨fun r found => ?_, List.forall_mem_cons.2 ⟨fun r found => ?_,
      List.forall_mem_singleton.2 fun r found => ?_⟩⟩ <;> cases found <;>
        exact .located (by decide)
  · exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩
  · rcases k with _ | _ | k <;> rfl

theorem idle_oneBox : (leaves oneBox).Idle :=
  (State.idle_iff (names := 2) fun _ => rfl).2 (by decide +kernel)

theorem idle_oneBoxLater : (leaves oneBoxLater).Idle :=
  (State.idle_iff (names := 2) fun _ => rfl).2 (by decide +kernel)

/-! ### One program after the other -/

/-- **Between two programs all values may move**, here as in `joint_move`. The second one answers as
it would have, in the model and in the machine. The bar of the machine starts from the beginning
after the move. -/
theorem moved_in_between :
    let programs := [oneBoxLater, assignInBox]
    let answers := [List.replicate 8 .ok, List.replicate 7 .ok ++ [.term "b" 0]]
    (InTurn State.query (fun c c' => ∃ place, JointMove c c' place) {} programs answers ∧
      answers = inTurn State.query {} programs) ∧
    InTurn Machine.query (fun k k' => k'.Nested ∧ k'.rule = k.rule ∧
      ∃ place, JointMove k.toState k'.toState place) {rule := swi} programs answers ∧
      answers = inTurn Machine.query {rule := swi} programs := by
  intro programs answers
  have turn : InTurn State.query (fun c c' => ∃ place, JointMove c c' place) {} programs answers :=
    .next (.move ⟨_, joint_move.1⟩ (.next .done))
  have move : ∃ place, JointMove (Machine.query {rule := swi} oneBoxLater).2.toState
      (Machine.toState {toState := leaves oneBox, rule := swi}) place := ⟨_, joint_move.1⟩
  have machine : InTurn Machine.query (fun k k' => k'.Nested ∧ k'.rule = k.rule ∧
      ∃ place, JointMove k.toState k'.toState place) {rule := swi} programs answers :=
    .next (.move (s' := {toState := leaves oneBox, rule := swi})
      ⟨.of_idle rfl rfl (Nat.zero_le _), rfl, move⟩ (.next .done))
  exact ⟨⟨turn, joint_moves_unnoticed turn (followingEnds_in_turn
      ⟨of_every newerToOlder_of_downward rfl, of_every newerToOlder_of_downward rfl, trivial⟩)⟩,
    machine, machine_joint_moves_unnoticed machine (machine_followingEnds_in_turn
      ⟨machine_downward rfl, machine_downward rfl, trivial⟩)⟩

/-- **And they may get the first numbers before every program**, in the model, in the machine and in
the one that decides at the retry. -/
theorem first_numbers :
    let programs := [oneBoxLater, assignInBox]
    let answers := [List.replicate 8 .ok, List.replicate 7 .ok ++ [.term "b" 0]]
    outs (leaves oneBoxLater).dense assignInBox = List.replicate 7 .ok ++ [.term "b" 0] ∧
    inTurn (fun (c : State String) ops => c.dense.query ops) {} programs = answers ∧
    inTurn (fun (k : Machine String) ops => k.dense.query ops) {rule := swi} programs = answers ∧
    inTurn (fun (m : Late String) ops => m.dense.query ops) {rule := swi} programs = answers := by
  intro programs answers
  have ends : Throughout State.query FollowingEnds {} programs := followingEnds_in_turn
    ⟨of_every newerToOlder_of_downward rfl, of_every newerToOlder_of_downward rfl, trivial⟩
  exact ⟨(dense_unnoticed rfl idle_oneBoxLater.allocated ends.2.1).symm, dense_between ends,
    machine_dense_between (machine_followingEnds_in_turn
      ⟨machine_downward rfl, machine_downward rfl, trivial⟩),
    late_dense_between (late_follows_in_turn ⟨late_downward rfl, late_downward rfl, trivial⟩)⟩

/-! ### A query that is undone -/

/-- `T = f(X), nb_linkval(k,T), X = a, ( true ; true )`, after a variable that is garbage. One
alternative is left open. -/
def linkedThenBound : List (Op String) :=
  [.fresh, .build true "f" [none], .put 0 2, const "a", .bind 1 3, .save]

/-- **After a query that is undone the machine starts from the beginning.** The term that was stored
for good is left. The retry takes back `X = a`, for this came after the store. Then `X` moves to the
number 0, and the machine goes on with no bar and no note (`late_undone_unnoticed`). A query that
only ends leaves the binding too (`State.ended`). And when it cuts the alternative that was saved for
it, there is nothing to retry. -/
theorem query_undone :
    let left := Late.after {rule := swi} (undoneQuery linkedThenBound 1)
    let cut := linkedThenBound ++ [.cut 2]
    let ask := [.get 0, .arg 0 0, .look 1]
    (left.next = 2 ∧ left.bar = 2 ∧ left.notes = [(0, 2), (0, 2), (0, 0)]) ∧
    (left.dense.bar = 0 ∧ left.dense.notes = [] ∧ left.dense.heap.log = [] ∧
      ∀ p < left.dense.next, Reads left.dense.toState (.var p)) ∧
    left.dense.outs ask = [.ok, .ok, .free] ∧
    (Late.after {rule := swi} linkedThenBound).ended.outs ask = [.ok, .ok, .term "a" 0] ∧
    (Late.after {rule := swi} (.save :: cut)).live = [] ∧
    (Late.after {rule := swi} (undoneQuery cut 0)).ended.outs ask = [.ok, .ok, .term "a" 0] := by
  intro left cut ask
  have undone := late_undone_unnoticed (m := {rule := swi}) (ops := linkedThenBound) (n := 1)
    (rest := ask) .empty (Late.allocated_after swi []) rfl rfl (late_follows_of_downward rfl)
  exact ⟨⟨rfl, rfl, rfl⟩, undone.2.1.2.2, undone.2.2.2.trans rfl, rfl, rfl, rfl⟩

/-! ## Moved one by one -/

/-- `nb_linkval(l,left(box(a))), nb_linkval(r,right(box(a)))`: each value has a box of its own. -/
def twoBoxes : List (Op String) :=
  [const "a", .build true "box" [some 0], .build true "left" [some 1], .build true "box" [some 0],
    .build true "right" [some 3], .put 0 2, .put 1 4]

/-- **When each value moves with a renaming of its own, a shared box becomes two.** Each value alone
is moved as in a joint move. But what is assigned in the box through `left` is no longer seen through
`right`. -/
theorem moved_one_by_one :
    JointMove (keeping (leaves oneBox) 0) (keeping (leaves twoBoxes) 0) id ∧
    JointMove (keeping (leaves oneBox) 1) (keeping (leaves twoBoxes) 1)
      (fun v => if v = 0 then 2 else 3) ∧
    outs (leaves oneBox) assignInBox = List.replicate 7 .ok ++ [.term "b" 0] ∧
    outs (leaves twoBoxes) assignInBox = List.replicate 7 .ok ++ [.term "a" 0] := by
  refine ⟨moves_alone [0, 1] rfl rfl rfl rfl rfl rfl (.located (by decide)) ?_ (by decide)
      (by decide) (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩),
    moves_alone [0, 2] rfl rfl rfl rfl rfl rfl (.located (by decide)) ?_ (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩), rfl, rfl⟩ <;>
    refine List.forall_mem_cons.2 ⟨fun r found => ?_, List.forall_mem_singleton.2 fun r found => ?_⟩
      <;> cases found <;> exact .located (by decide)

/-- `nb_linkval(l,left(X)), nb_linkval(r,right(X))`: two values share a free variable. -/
def oneFree : List (Op String) :=
  [.build true "left" [none], .build true "right" [some 0], .put 0 1, .put 1 2]

/-- `nb_linkval(l,left(X)), nb_linkval(r,right(Y))`. -/
def ownFree : List (Op String) :=
  [.build true "left" [none], .fresh, .build true "right" [some 2], .put 0 1, .put 1 3]

/-- `nb_getval(l,left(X)), nb_getval(r,right(Y)), X = a`: what is `Y`? -/
def bindThrough : List (Op String) :=
  [.get 0, .get 1, .arg 0 0, const "a", .bind 2 3, .arg 1 0, .look 4]

/-- **The same with a shared free variable**: what a later program binds through one value it finds
bound in the other. After the values have moved one by one it does not. -/
theorem free_moved_one_by_one :
    JointMove (keeping (leaves oneFree) 0) (keeping (leaves ownFree) 0) id ∧
    JointMove (keeping (leaves oneFree) 1) (keeping (leaves ownFree) 1) (· + 1) ∧
    outs (leaves oneFree) bindThrough = List.replicate 6 .ok ++ [.term "a" 0] ∧
    outs (leaves ownFree) bindThrough = List.replicate 6 .ok ++ [.free] := by
  refine ⟨moves_alone [0] rfl rfl rfl rfl rfl rfl (.located (by decide))
      (List.forall_mem_singleton.2 nofun) (by decide) (by decide) (List.forall_mem_singleton.2 rfl),
    moves_alone [0, 1] rfl rfl rfl rfl rfl rfl (.located (by decide))
      (List.forall_mem_cons.2 ⟨nofun, List.forall_mem_singleton.2 fun r found => ?_⟩) (by decide)
      (by decide) (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩), rfl, rfl⟩
  cases found
  exact .var (by decide)

/-! ## Each condition -/

/-- `nb_linkval(l,box(a)), nb_linkval(r,box(a))`. -/
def twoEqual : List (Op String) :=
  [const "a", .build true "box" [some 0], .build true "box" [some 0], .put 0 1, .put 1 2]

/-- `B = box(a), nb_linkval(l,B), nb_linkval(r,B)`. -/
def madeOne : List (Op String) :=
  [const "a", .build true "box" [some 0], .put 0 1, .put 1 1]

/-- **Equal is not the same.** Both arguments move to one place, and all contents are right. Only the
order is missing, by which two variables stay two. Then `same_term/2` tells, and so does
`nb_getval(l,B), nb_getval(r,C), nb_linkarg(1,B,b), arg(1,C,X)`. -/
theorem equal_not_same :
    (∀ v < (leaves twoEqual).next, (leaves madeOne).heap.store 0 =
      ((leaves twoEqual).heap.store v).map (Ref.move fun _ => 0)) ∧
    (∀ k, (leaves madeOne).kept k = ((leaves twoEqual).kept k).map (Ref.move fun _ => 0)) ∧
    outs (leaves twoEqual) [.get 0, .get 1, .same 0 1] = [.ok, .ok, .no] ∧
    outs (leaves madeOne) [.get 0, .get 1, .same 0 1] = [.ok, .ok, .ok] ∧
    (let assign := [.get 0, .get 1, const "b", .assign false 0 0 (some 2), .arg 1 0, .look 3]
     outs (leaves twoEqual) assign = List.replicate 5 .ok ++ [.term "a" 0] ∧
     outs (leaves madeOne) assign = List.replicate 5 .ok ++ [.term "b" 0]) := by
  refine ⟨fun v lt => ?_, fun k => ?_, rfl, rfl, rfl, rfl⟩
  · have lt : v < 2 := lt
    match v, lt with
    | 0, _ | 1, _ => rfl
  · rcases k with _ | _ | k <;> rfl

/-- `nb_linkval(l,f(X)), nb_linkval(r,g(Y))`, with `X` the older. -/
def older : List (Op String) :=
  [.build true "f" [none], .build true "g" [none], .put 0 1, .put 1 3]

/-- The same with `Y` the older. -/
def exchanged : List (Op String) :=
  [.build true "g" [none], .build true "f" [none], .put 0 3, .put 1 1]

/-- **The order of two free variables shows.** `nb_getval(l,f(X)), nb_getval(r,g(Y)), X @< Y` holds
before the exchange and not after it. It shows without `@<` as well, since the newer variable refers
to the older one when they are unified (`swapped_tells`). -/
theorem order_shows :
    (∀ v < (leaves older).next, (leaves exchanged).heap.store (1 - v) =
      ((leaves older).heap.store v).map (Ref.move (1 - ·))) ∧
    (∀ k, (leaves exchanged).kept k = ((leaves older).kept k).map (Ref.move (1 - ·))) ∧
    outs (leaves older) [.get 0, .get 1, .arg 0 0, .arg 1 0, .older 2 3] =
      List.replicate 4 .ok ++ [.ok] ∧
    outs (leaves exchanged) [.get 0, .get 1, .arg 0 0, .arg 1 0, .older 2 3] =
      List.replicate 4 .ok ++ [.no] := by
  refine ⟨fun v lt => ?_, fun k => ?_, rfl, rfl⟩
  · have lt : v < 2 := lt
    match v, lt with
    | 0, _ | 1, _ => rfl
  · rcases k with _ | _ | k <;> rfl

/-- `nb_linkval(l,f(a)), nb_linkval(r,g(b))`. -/
def twoValues : List (Op String) :=
  [const "a", .build true "f" [some 0], const "b", .build true "g" [some 2], .put 0 1, .put 1 3]

/-- Three queries. The first reads the first value, the second makes a new term, and only the third
reads the second value. -/
def threeQueries : List (List (Op String)) :=
  [[.get 0, .arg 0 0, .look 1], [const "c", .build true "h" [some 0]], [.get 1, .arg 0 0, .look 1]]

/-- **A value has to move with the others although no query reads it until the third one.** The first
value moves, and keeps its place here. The second is left as it is, with an argument at a number that
is free to be used again. The first two queries answer as they should. The second gives the number
away, and the third finds its term there. -/
theorem third_query :
    let left := {leaves twoValues with next := 1}
    JointMove (keeping (leaves twoValues) 0) (keeping left 0) id ∧
    inTurn State.query (leaves twoValues) threeQueries =
      [[.ok, .ok, .term "a" 0], [.ok, .ok], [.ok, .ok, .term "b" 0]] ∧
    inTurn State.query left threeQueries =
      [[.ok, .ok, .term "a" 0], [.ok, .ok], [.ok, .ok, .term "c" 0]] := by
  refine ⟨moves_alone [0] rfl rfl rfl rfl rfl rfl (.located (by decide))
    (List.forall_mem_singleton.2 fun r found => ?_) (by decide) (by decide)
    (List.forall_mem_singleton.2 rfl), rfl, rfl⟩
  cases found
  exact .located (by decide)

/-- **Following variables has to end.** Where two variables refer to each other, how far following
goes depends on how many variables there are. So a joint move that changes only their number
shows. -/
theorem joint_move_in_circle :
    JointMove circle {circle with next := 3} id ∧ ¬ FollowingEnds circle [.older 0 1] ∧
    outs circle [.older 0 1] = [.ok] ∧ outs {circle with next := 3} [.older 0 1] = [.no] := by
  have low {v : ℕ} (read : Reads circle (.var v)) : v < 2 := by
    have within : (Ref.var v : Ref String).Within (· < 2) fun _ => True := by
      rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, _⟩
      · refine reaches.within (fun w r _ found => ?_) ?_
        · cases found
          exact .var (Nat.lt_succ_of_le (Nat.sub_le 1 w))
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact .var (by decide)
          · exact List.mem_singleton.1 mem ▸ .var (by decide)
      · cases found
    cases within with
    | var lt => exact lt
  have move : JointMove circle {circle with next := 3} id :=
    ⟨rfl, rfl, fun _ _ _ _ => id, fun _ read => Nat.lt_succ_of_lt (low read),
      ⟨fun _ _ _ => rfl, rfl, fun _ => rfl⟩⟩
  exact ⟨move, fun ends => absurd (move.outs_eq (fun _ => low) ends) (by decide), rfl, rfl⟩

/-! ## The identity of a location -/

/-- `T = f(V), S = g(V)`: the argument of `T` is the free variable, and that of `S` refers to it.
Registers: 0 `V`, 1 `T`, 2 `S`. -/
def argumentRefers : List (Op String) := [.build true "f" [none], .build true "g" [some 0]]

/-- **What is assigned through one path can be seen through another one that leads to another
location.** The argument of `S` refers to the argument of `T`. So who comes through `S` sees what
`nb_setarg/3` assigns to the argument of `T`, and who comes through `T` does not see what it assigns
to the argument of `S`. The locations are 0 and 1, and the way goes from 1 to 0 only
(`change_seen_iff`). The argument of `T` is free, so the second test alone tells that there are two
locations, for a change that is undone later as well (`change_seen_iff_eq`). The argument of `S` is
bound to a variable, and the first test does not tell. (`setarg/3` binds an argument that is free,
and then both see it: `setarg_free`.) -/
theorem seen_in_another_location :
    let c := after {} argumentRefers
    let way (v w : ℕ) := ∃ l, Passes c.heap.store (.var v) l (.var w)
    (c.ArgumentAt 1 0 0 ∧ c.ArgumentAt 2 0 1) ∧
    (outs c (seesChange false 3 1 0 2 0) = [.ok, .ok, .ok, .ok] ∧ way 1 0) ∧
    (outs c (seesChange false 3 2 0 1 0) = [.ok, .ok, .ok, .no] ∧ ¬ way 0 1) ∧
    ∀ undone, outs c (seesChange undone 3 2 0 1 0) ≠ [.ok, .ok, .ok, .ok] := by
  intro c way
  have sound : Sound c := Sound.empty.after (storesSettled_of_settles (n := 9) rfl)
  have allocated := fun v read => (sound.reads _ (.head _) v read).1
  have at_f : c.ArgumentAt 1 0 0 := ⟨"f", [0], rfl, rfl⟩
  have at_g : c.ArgumentAt 2 0 1 := ⟨"g", [1], rfl, rfl⟩
  have free (u : ℕ) : c.heap.store 0 ≠ some (.var u) := nofun
  exact ⟨⟨at_f, at_g⟩, ⟨rfl, (change_seen_iff sound.leads allocated at_f at_g false).1 rfl⟩, ⟨rfl,
    fun path => nomatch (change_seen_iff sound.leads allocated at_g at_f false).2 path⟩,
    fun undone seen => nomatch (change_seen_iff_eq sound.leads allocated at_g at_f free undone).1 seen⟩

/-- `nb_getval(l,left(B)), nb_getval(r,right(C)), …`: the registers 2 and 3 hold `B` and `C`. -/
def lookInside : List (Op String) := [.get 0, .get 1, .arg 0 0, .arg 1 0]

/-- **Two terms that are one stay one in a joint move, and become two when they move one by one.**
The box has one location through both values. It has one after `joint_move`, and then each of the two
shows what is assigned to the other (`one_location_iff`). After `moved_one_by_one` the two have a
location each. -/
theorem one_box_stays_one :
    let before := after (leaves oneBoxLater) lookInside
    let joint := after (leaves oneBox) lookInside
    let single := after (leaves twoBoxes) lookInside
    before.SameLocations joint ∧ ¬ before.SameLocations single ∧
    (before.ArgumentAt 2 0 2 ∧ before.ArgumentAt 3 0 2) ∧
    (∀ v w, joint.ArgumentAt 2 0 v → joint.ArgumentAt 3 0 w → v = w) ∧
    ∀ v w, single.ArgumentAt 2 0 v → single.ArgumentAt 3 0 w → v ≠ w := by
  intro before joint single
  have at_b : before.ArgumentAt 2 0 2 := ⟨"box", [2], rfl, rfl⟩
  have at_c : before.ArgumentAt 3 0 2 := ⟨"box", [2], rfl, rfl⟩
  have sound (program : List (Op String)) (idle : (leaves program).Idle)
      (ok : every (settles 9) (leaves program) lookInside = true) :
      Sound (after (leaves program) lookInside) := idle.sound.after (storesSettled_of_settles ok)
  have one := sound oneBox idle_oneBox rfl
  have two := sound twoBoxes
    ((State.idle_iff (names := 2) fun _ => rfl).2 (by decide +kernel)) rfl
  have joint_one (v w : ℕ) (at_v : joint.ArgumentAt 2 0 v) (at_w : joint.ArgumentAt 3 0 w) :
      v = w :=
    (one_location_iff one.leads (fun v read => (one.reads _ (.head _) v read).1) at_v at_w true).2
      ⟨rfl, rfl⟩
  have single_two (v w : ℕ) (at_v : single.ArgumentAt 2 0 v) (at_w : single.ArgumentAt 3 0 w) :
      v ≠ w := fun same =>
    nomatch ((one_location_iff two.leads (fun v read => (two.reads _ (.head _) v read).1) at_v at_w
      true).1 same).1
  have same : before.SameLocations joint := joint_move.1.sameLocations idle_oneBoxLater.allocated
    (idle_oneBoxLater.sound.followingEnds (storesSettled_of_settles (n := 9) rfl))
  refine ⟨same, fun same => ?_, ⟨at_b, at_c⟩, joint_one, single_two⟩
  obtain ⟨p, q, at_p, at_q, iff, _⟩ := same at_b at_c
  exact single_two p q at_p at_q (iff.1 rfl)

/-- When all values move before a query, it gets the same answers, and its registers lead to the same
locations at the end. -/
theorem moved_before {program ops : List (Op String)} (ends : Throughout Machine.query
    Machine.FollowingEnds {rule := swi} [program, ops]) :
    let start := (Machine.after {rule := swi} program).ended
    start.outs ops = start.dense.outs ops ∧
      (start.after ops).toState.SameLocations (start.dense.after ops).toState := by
  intro start
  have all : start.Allocated := (Machine.Allocated.empty.after program).ended
  have reads (v : ℕ) (read : Reads start.toState (.var v)) : v < start.next := by
    cases all.now.of_reads read with
    | var lt => exact lt
  have move := State.dense_jointMove rfl reads
  have nested : start.dense.Nested := .of_idle move.live' rfl (Nat.zero_le _)
  exact ⟨move.machine_outs_eq reads all.toNested nested rfl ends.2.1,
    move.machine_sameLocations reads all.toNested nested rfl ends.2.1⟩

/-- They may move in the middle of the query too, after `first`. -/
theorem moved_inside {program first last : List (Op String)} :
    let start := (Late.after {rule := swi} program).ended
    (start.after first).live = [] →
    Throughout Late.query (fun m ops => m.layered.Follows ops) {rule := swi} [program, first ++ last] →
    ((start.after first).dense.after last).toState.SameLocations
      (start.after (first ++ last)).toState := by
  intro start live ends
  have whole := Late.Run.of_run {rule := swi} program []
  rw [List.append_nil] at whole
  obtain ⟨_, noted, _, same⟩ := ((Late.Renumbered.empty swi).run whole ends.1).2
  have before := Late.Run.of_run start first last
  have like : (start.after first).Renumbered (start.after first) := ⟨noted.after first,
    noted.after first, live, (noted.after first).renumbered (before.allocated noted same.allocated)⟩
  obtain ⟨all, split, same⟩ :=
    (before.trans (like.run_dense last)).sameLocations noted same.allocated ends.2.1
  rw [List.append_nil] at split
  exact split ▸ same

/-- **It is the same in the machines.** All values get the first numbers before the query
(`JointMove.machine_sameLocations`). On the machine that decides at the retry they may get them in the
middle of it, after it has read both values (`Late.Run.sameLocations`). Then `B` and `C` have one
location exactly when they had one before. -/
theorem one_box_in_the_machines :
    let before (program : List (Op String)) :=
      ((Machine.after {rule := swi} program).ended.dense.after lookInside).toState
    let inside (program : List (Op String)) := (((Late.after {rule := swi} program).ended.after
      [.get 0, .get 1]).dense.after [.arg 0 0, .arg 1 0]).toState
    ((∃ p, (before oneBoxLater).ArgumentAt 2 0 p ∧ (before oneBoxLater).ArgumentAt 3 0 p) ∧
      ∃ p q, p ≠ q ∧ (before twoBoxes).ArgumentAt 2 0 p ∧ (before twoBoxes).ArgumentAt 3 0 q) ∧
    (∀ v w, (inside oneBoxLater).ArgumentAt 2 0 v → (inside oneBoxLater).ArgumentAt 3 0 w → v = w) ∧
    ∀ v w, (inside twoBoxes).ArgumentAt 2 0 v → (inside twoBoxes).ArgumentAt 3 0 w → v ≠ w := by
  refine ⟨⟨?_, ?_⟩, fun v w at_v at_w => ?_, fun v w at_v at_w => ?_⟩
  · obtain ⟨p, q, at_p, at_q, iff, _⟩ := (moved_before (program := oneBoxLater) (ops := lookInside)
      (machine_followingEnds_in_turn ⟨machine_downward rfl, machine_downward rfl, trivial⟩)).2
      (x := 2) (y := 3) (i := 0) (j := 0) ⟨"box", [2], rfl, rfl⟩ ⟨"box", [2], rfl, rfl⟩
    exact ⟨p, at_p, iff.1 rfl ▸ at_q⟩
  · obtain ⟨p, q, at_p, at_q, iff, _⟩ := (moved_before (program := twoBoxes) (ops := lookInside)
      (machine_followingEnds_in_turn ⟨machine_downward rfl, machine_downward rfl, trivial⟩)).2
      (x := 2) (y := 3) (i := 0) (j := 0) ⟨"box", [0], rfl, rfl⟩ ⟨"box", [2], rfl, rfl⟩
    exact ⟨p, q, fun same => (nomatch iff.2 same : False), at_p, at_q⟩
  · obtain ⟨p, q, ⟨_, _, held, at_p⟩, ⟨_, _, held', at_q⟩, iff, _⟩ := moved_inside
      (program := oneBoxLater) (first := [.get 0, .get 1]) (last := [.arg 0 0, .arg 1 0]) rfl
      (late_follows_in_turn ⟨late_downward rfl, late_downward rfl, trivial⟩) at_v at_w
    cases held
    cases held'
    exact iff.2 (Option.some.inj (at_p.symm.trans at_q))
  · obtain ⟨p, q, ⟨_, _, held, at_p⟩, ⟨_, _, held', at_q⟩, iff, _⟩ := moved_inside
      (program := twoBoxes) (first := [.get 0, .get 1]) (last := [.arg 0 0, .arg 1 0]) rfl
      (late_follows_in_turn ⟨late_downward rfl, late_downward rfl, trivial⟩) at_v at_w
    cases held
    cases held'
    cases at_p
    cases at_q
    exact fun same => nomatch iff.1 same

/-! ## What programs can tell apart -/

/-- **The two states of `order_shows` do not match**, as the comparison finds
(`State.Idle.compared_iff`). -/
theorem exchanged_do_not_match (m : Moves String) : ¬ Matching (leaves older) (leaves exchanged) m :=
  have idle : (leaves older).Idle :=
    (State.idle_iff (names := 2) fun _ => rfl).2 (by decide +kernel)
  have idle' : (leaves exchanged).Idle :=
    (State.idle_iff (names := 2) fun _ => rfl).2 (by decide +kernel)
  fun same => absurd ((idle.compared_iff idle' (names := 2) (fun _ => rfl) fun _ => rfl).2
    (same.in_order idle idle')) (by decide +kernel)

open Classical in
/-- **A state matches itself in one way only**: every variable that counts goes with itself
(`Matching.moved_iff`). -/
theorem matches_itself {c : State F} {m : Moves F} (matching : Matching c c m) (v p : ℕ) :
    m.moved v p ↔ Counts c v ∧ v = p :=
  matching.moved_iff.trans ⟨fun ⟨counts, counts', same⟩ =>
    ⟨counts, Nat.count_injective counts counts' same⟩, fun ⟨counts, same⟩ =>
      ⟨counts, same ▸ counts, same ▸ rfl⟩⟩

/-- `nb_linkval(k,f(X)), X = a`: the variable is not an argument, the term refers to it. -/
def boundPart : List (Op String) :=
  [.build false "f" [none], const "a", .bind 0 2, .put 0 1]

/-- `nb_linkval(k,f(a))`. -/
def valuePart : List (Op String) := [const "a", .build false "f" [some 0], .put 0 1]

theorem idle_boundPart : (leaves boundPart).Idle :=
  (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)

theorem idle_valuePart : (leaves valuePart).Idle :=
  (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)

/-- The bound variable is read, but it does not count. -/
theorem boundPart_counts (v : ℕ) : ¬ Counts (leaves boundPart) v := fun counts =>
  (by decide +kernel : ∀ v < (leaves boundPart).next, ¬ (leaves boundPart).Counted 1 v) v
    (idle_boundPart.allocated v counts.reads) ((idle_boundPart.counted_iff fun _ => rfl).2 counts)

/-- **So no program finds it free, and none writes it** (`counts_iff`). Some program does find the
location in `oneBox` free or writes it. -/
theorem bound_is_not_found :
    let found (c : State String) (v : ℕ) := ∃ ops, FollowingEnds c ops ∧
      ((∃ x, (after c ops).value x = some (.var v)) ∨
        ∃ op undone, written (after c ops) op = some (v, undone))
    Reads (leaves boundPart) (.var 0) ∧ ¬ found (leaves boundPart) 0 ∧ found (leaves oneBox) 0 := by
  refine ⟨.inr ⟨0, _, rfl, .part (List.mem_singleton.2 rfl) .here⟩, fun found => boundPart_counts 0
    ((counts_iff idle_boundPart (by decide)).2 found),
    (counts_iff idle_oneBox (by decide)).1 (.inr ⟨"box", [0], .head _,
      .inr ⟨0, _, rfl, .cell (List.mem_singleton.2 rfl) (.bound rfl .here)⟩⟩)⟩

/-- **A bound variable that is not an argument may give way to its value.** No variable counts in
either state, and the comparison skips the bound one. So no program tells them apart. -/
theorem bound_gives_way :
    Matching (leaves boundPart) (leaves valuePart)
      (movesInOrder (leaves boundPart) (leaves valuePart)) ∧
    ∀ ops, FollowingEnds (leaves boundPart) ops →
      outs (leaves boundPart) ops = outs (leaves valuePart) ops :=
  have matching := (idle_boundPart.compared_iff idle_valuePart (names := 1) (fun _ => rfl)
    fun _ => rfl).1 (by decide +kernel)
  ⟨matching, (indistinguishable_iff idle_boundPart idle_valuePart).2 matching⟩

/-- **Machines whose rule goes by the functor do not tell them apart either**, with a log
(`machine_indistinguishable_iff`), or when they decide at the retry (`Late.compared_iff_outs`). -/
theorem machines_do_not_tell :
    let left (program : List (Op String)) := (Machine.after {rule := swi} program).ended
    let late (program : List (Op String)) := (Late.after {rule := swi} program).ended
    (∀ ops, (left boundPart).FollowingEnds ops →
      (left boundPart).outs ops = (left valuePart).outs ops) ∧
    ∀ ops, (late boundPart).layered.Follows ops →
      (late boundPart).outs ops = (late valuePart).outs ops := by
  have nested (program : List (Op String)) : (Machine.after {rule := swi} program).ended.Nested :=
    (Machine.Allocated.empty.after program).toNested.ended
  have noted (program : List (Op String)) : (Late.after {rule := swi} program).ended.Noted :=
    .of_idle rfl rfl rfl (Late.Noted.empty.after program).bar
  exact ⟨(machine_indistinguishable_iff idle_boundPart idle_valuePart (nested boundPart)
      (nested valuePart) rfl ⟨_, _, rfl⟩).2 bound_gives_way.1,
    (Late.compared_iff_outs (names := 1) idle_boundPart idle_valuePart (noted boundPart)
      (noted valuePart) rfl ⟨_, _, rfl⟩ (fun _ => rfl) fun _ => rfl).1 (by decide +kernel)⟩

/-- `nb_linkval(k,f(X,Y)), X = a, Y = a`. -/
def twoParts : List (Op String) :=
  [.build false "f" [none, none], const "a", .bind 0 3, .bind 1 3, .put 0 2]

/-- `nb_linkval(k,f(X,X)), X = a`. -/
def onePart : List (Op String) :=
  [.fresh, .build false "f" [some 0, some 0], const "a", .bind 0 2, .put 0 1]

/-- **And two of them may become one**, when they have the same value. -/
theorem two_become_one (ops : List (Op String)) (ends : FollowingEnds (leaves twoParts) ops) :
    outs (leaves twoParts) ops = outs (leaves onePart) ops :=
  have idle : (leaves twoParts).Idle :=
    (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)
  have idle' : (leaves onePart).Idle :=
    (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)
  (idle.compared_iff_outs idle' (names := 1) (fun _ => rfl) fun _ => rfl).1 (by decide +kernel) ops ends

/-- `X = f(X), nb_linkval(k,X)`. -/
def oneTurn (located : Bool) : List (Op String) :=
  [.fresh, .build located "f" [some 0], .bind 0 1, .put 0 1]

/-- `X = f(f(X)), nb_linkval(k,X)`. -/
def twoTurns (located : Bool) : List (Op String) :=
  [.fresh, .build located "f" [some 0], .build located "f" [some 1], .bind 0 2, .put 0 2]

/-- **A cycle may close in another place**, as long as its terms share their arguments: no program
tells `X = f(X)` from `X = f(f(X))` then. With locations there are two terms in the second one, and
`arg(1,X,Y), same_term(X,Y)` tells. -/
theorem cycle_unrolled :
    (∀ ops, FollowingEnds (leaves (oneTurn false)) ops →
      outs (leaves (oneTurn false)) ops = outs (leaves (twoTurns false)) ops) ∧
    ¬ State.Compared 1 (leaves (oneTurn true)) (leaves (twoTurns true)) ∧
    outs (leaves (oneTurn true)) [.get 0, .arg 0 0, .same 0 1] = [.ok, .ok, .ok] ∧
    outs (leaves (twoTurns true)) [.get 0, .arg 0 0, .same 0 1] = [.ok, .ok, .no] :=
  have idle : (leaves (oneTurn false)).Idle :=
    (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)
  have idle' : (leaves (twoTurns false)).Idle :=
    (State.idle_iff (names := 1) fun _ => rfl).2 (by decide +kernel)
  ⟨(idle.compared_iff_outs idle' (names := 1) (fun _ => rfl) fun _ => rfl).1 (by decide +kernel),
    by decide +kernel, rfl, rfl⟩

/-- `( nb_getval(k,T), S = f(X), nb_linkval(l,T), X = a, nb_linkval(m,S), fail ; nb_getval(m,S) )`,
with `nb_getval(k,T)` before the save. What is the argument of `S`? -/
def storeAgain : List (Op String) :=
  [.get 0, .save, .build false "f" [none], .put 1 0, const "a", .bind 1 3, .put 2 2, .retry,
    .get 2, .arg 1 0, .look 2]

/-- **A machine whose rule looks at the whole term can tell a bound variable from its value.** The
rule lets a term pass in which no variable stands. So `nb_linkval(l,T)` raises the bar where `T` is
`f(X)` with `X = a`, and not where it is `f(a)`. Only then does the later binding get a record. Under
a rule that goes by the functor the bar goes up for both (`machine_indistinguishable_iff`), and the
model has no bar. -/
theorem machine_tells_bound :
    let left (rule : Rule String) (program : List (Op String)) : Machine String :=
      (Machine.after {rule := rule} program).ended
    let small : Rule String := .byFunctor (fun _ _ => true) false
    (left {} boundPart).outs storeAgain = List.replicate 10 .ok ++ [.free] ∧
    (left {} valuePart).outs storeAgain = List.replicate 10 .ok ++ [.term "a" 0] ∧
    (left small boundPart).outs storeAgain = List.replicate 10 .ok ++ [.free] ∧
    (left small valuePart).outs storeAgain = List.replicate 10 .ok ++ [.free] ∧
    outs (leaves boundPart) storeAgain = List.replicate 10 .ok ++ [.free] ∧
    outs (leaves valuePart) storeAgain = List.replicate 10 .ok ++ [.free] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Mettapedia.Machines.AssignableArguments.Controls
