module

public import Mettapedia.Machines.AssignableArguments.Indistinguishable
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: values that move together, and what programs can tell apart

**Values that move together.** Two values share a box and move to the first numbers (`joint_move`).
What goes wrong without a condition of `JointMove`:

* *Moved one by one.* Each value moves as in a joint move, but with a renaming of its own. Then a
  shared box becomes two (`moved_one_by_one`), and so does a shared free variable
  (`free_moved_one_by_one`).
* *Equal is not the same.* Two equal boxes stay two (`equal_not_same`).
* *Order.* Two free variables may not be exchanged (`order_shows`).
* *All of them.* A value that no program reads until the third query has to move with the others
  (`third_query`).
* Following variables has to end (`joint_move_in_circle`).

**The identity of a location.** What is assigned through one path can be seen through another one
although the locations differ (`seen_in_another_location`).

**What programs can tell apart.** A bound variable that is not an argument may give way to its value
(`bound_gives_way`), and two of them may become one (`two_become_one`). A machine whose rule looks at
the whole term can tell the first of these (`machine_tells_bound`).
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
to the argument of `S`. The locations are 0 and 1. (`setarg/3` binds an argument that is free, and
then both see it: `setarg_free`.) -/
theorem seen_in_another_location :
    let c := after {} argumentRefers
    c.ArgumentAt 1 0 0 ∧ c.ArgumentAt 2 0 1 ∧
    outs c (seesChange false 3 1 0 2 0) = [.ok, .ok, .ok, .ok] ∧
    outs c (seesChange false 3 2 0 1 0) = [.ok, .ok, .ok, .no] :=
  ⟨⟨"f", [0], rfl, rfl⟩, ⟨"g", [1], rfl, rfl⟩, rfl, rfl⟩

/-! ## What programs can tell apart -/

/-- The moves that only skip bound variables, those of `S` in one state and of `S'` in the other. -/
def skips (c c' : State F) (S S' : ℕ → Prop) : Moves F where
  replaced v t := S v ∧ c.heap.store v = some t
  inserted p t := S' p ∧ c'.heap.store p = some t

/-- Where no argument has a location and each variable that is read is bound, none counts. -/
theorem counts_none {c : State F} (S : ℕ → Prop) (regs : c.regs = [])
    (kept : ∀ k r, c.kept k = some r → r.Within S fun _ => False)
    (store : ∀ v, S v → ∃ r, c.heap.store v = some r ∧ r.Within S fun _ => False) (v : ℕ) :
    ¬ Counts c v := by
  have within {t : Ref F} (read : Reads c t) : t.Within S fun _ => False :=
    within_of_reads regs kept (fun v r at_v found => by
      obtain ⟨r', found', within⟩ := store v at_v
      exact Option.some.inj (found'.symm.trans found) ▸ within) read
  rintro (⟨read, free⟩ | ⟨f, cells, mem, read⟩)
  · cases within read with
    | var at_v =>
      obtain ⟨r, found, _⟩ := store v at_v
      cases free.symm.trans found
  · cases within read with
    | located none => exact (none v mem).2

/-- Then it is enough that the kept values correspond. -/
theorem matching_of_none {c c' : State F} {S S' : ℕ → Prop} (none : ∀ v, ¬ Counts c v)
    (none' : ∀ p, ¬ Counts c' p) (regs : c.regs = []) (regs' : c'.regs = [])
    (lt : ∀ v, S v → v < c.next) (lt' : ∀ p, S' p → p < c'.next)
    (kept : ∀ k, Option.Rel ((skips c c' S S').Sends fun _ n => n = 0) (c.kept k) (c'.kept k)) :
    Matching c c' (skips c c' S S') where
  counts _ _ := False.elim
  all v counts := (none v counts).elim
  all' p counts := (none' p counts).elim
  alike :=
    { fits := ⟨False.elim, False.elim, fun is => lt _ is.1, fun is => lt' _ is.1, False.elim,
        False.elim, False.elim, False.elim⟩
      store := fun _ _ => False.elim
      replaced := fun _ _ is => is.2
      inserted := fun _ _ is => is.2
      regs := by
        show List.Forall₂ _ c.regs c'.regs
        rw [regs, regs']
        exact .nil
      kept := kept }

/-- `nb_linkval(k,f(X)), X = a`: the variable is not an argument, the term refers to it. -/
def boundPart : List (Op String) :=
  [.build false "f" [none], const "a", .bind 0 2, .put 0 1]

/-- `nb_linkval(k,f(a))`. -/
def valuePart : List (Op String) := [const "a", .build false "f" [some 0], .put 0 1]

/-- **A bound variable that is not an argument may give way to its value.** No variable counts in
either state, and the values correspond when the variable is skipped. So no program tells them
apart. -/
theorem bound_gives_way :
    Matching (leaves boundPart) (leaves valuePart)
      (skips (leaves boundPart) (leaves valuePart) (· = 0) fun _ => False) ∧
    ∀ ops, FollowingEnds (leaves boundPart) ops →
      outs (leaves boundPart) ops = outs (leaves valuePart) ops := by
  have matching : Matching (leaves boundPart) (leaves valuePart)
      (skips (leaves boundPart) (leaves valuePart) (· = 0) fun _ => False) := by
    refine matching_of_none (counts_none (· = 0) rfl (fun k r found => ?_) fun v eq => ?_)
      (counts_none (fun _ => False) rfl (fun k r found => ?_) fun _ no => no.elim) rfl rfl
      (fun _ eq => eq ▸ (by decide)) (fun _ no => no.elim) fun k => ?_
    · rcases k with _ | k
      · cases found
        exact .shared (List.forall_mem_singleton.2 (.var rfl))
      · cases found
    · subst eq
      exact ⟨_, rfl, .located nofun⟩
    · rcases k with _ | k
      · cases found
        exact .shared (List.forall_mem_singleton.2 (.located nofun))
      · cases found
    · rcases k with _ | k
      · refine .some (.shared rfl fun i r r' at_i at_i' => ?_)
        rcases i with _ | i
        · cases at_i
          cases at_i'
          exact .replaced ⟨rfl, rfl⟩ (.located rfl nofun)
        · cases at_i
      · exact .none
  exact ⟨matching, fun ops ends => matching.outs_eq rfl rfl (.inl ends)⟩

/-- `nb_linkval(k,f(X,Y)), X = a, Y = a`. -/
def twoParts : List (Op String) :=
  [.build false "f" [none, none], const "a", .bind 0 3, .bind 1 3, .put 0 2]

/-- `nb_linkval(k,f(X,X)), X = a`. -/
def onePart : List (Op String) :=
  [.fresh, .build false "f" [some 0, some 0], const "a", .bind 0 2, .put 0 1]

/-- **And two of them may become one**, when they have the same value. -/
theorem two_become_one :
    Matching (leaves twoParts) (leaves onePart)
      (skips (leaves twoParts) (leaves onePart) (· < 2) (· = 0)) ∧
    ∀ ops, FollowingEnds (leaves twoParts) ops →
      outs (leaves twoParts) ops = outs (leaves onePart) ops := by
  have matching : Matching (leaves twoParts) (leaves onePart)
      (skips (leaves twoParts) (leaves onePart) (· < 2) (· = 0)) := by
    refine matching_of_none (counts_none (· < 2) rfl (fun k r found => ?_) fun v lt => ?_)
      (counts_none (· = 0) rfl (fun k r found => ?_) fun v eq => ?_) rfl rfl (fun _ => id)
      (fun _ eq => eq ▸ (by decide)) fun k => ?_
    · rcases k with _ | k
      · cases found
        exact .shared (List.forall_mem_cons.2 ⟨.var (by decide),
          List.forall_mem_singleton.2 (.var (by decide))⟩)
      · cases found
    · match v, lt with
      | 0, _ | 1, _ => exact ⟨_, rfl, .located nofun⟩
    · rcases k with _ | k
      · cases found
        exact .shared (List.forall_mem_cons.2 ⟨.var rfl, List.forall_mem_singleton.2 (.var rfl)⟩)
      · cases found
    · subst eq
      exact ⟨_, rfl, .located nofun⟩
    · have part (v : ℕ) (lt : v < 2) :
          (skips (leaves twoParts) (leaves onePart) (· < 2) (· = 0)).Sends (fun _ n => n = 0)
            (.var v) (.var 0) := by
        have value : (skips (leaves twoParts) (leaves onePart) (· < 2) (· = 0)).Sends
            (fun _ n => n = 0) (.located "a" []) (.located "a" []) := .located rfl nofun
        have bound : (skips (leaves twoParts) (leaves onePart) (· < 2) (· = 0)).inserted 0
            (.located "a" []) := ⟨rfl, rfl⟩
        refine .replaced (t := .located "a" []) ⟨lt, ?_⟩ (Moves.Meets.inserted bound value.meets).sends
        match v, lt with
        | 0, _ | 1, _ => rfl
      rcases k with _ | k
      · refine .some (.shared rfl fun i r r' at_i at_i' => ?_)
        rcases i with _ | _ | i
        · cases at_i
          cases at_i'
          exact part 0 (by decide)
        · cases at_i
          cases at_i'
          exact part 1 (by decide)
        · cases at_i
      · exact .none
  exact ⟨matching, fun ops ends => matching.outs_eq rfl rfl (.inl ends)⟩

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
