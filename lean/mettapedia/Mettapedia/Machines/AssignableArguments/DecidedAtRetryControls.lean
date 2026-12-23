module

public import Mettapedia.Machines.AssignableArguments.DecidedByReading
public import Mettapedia.Machines.AssignableArguments.LostRecords
public import Mettapedia.Machines.AssignableArguments.NewestStore
public import Mettapedia.Machines.AssignableArguments.CollectionControls
public import Mettapedia.Machines.AssignableArguments.FrontierControls

/-!
# Controls: deciding at the retry, and collections on the way

The goals stand in a clause here: an alternative is open from the start, and nothing is there before
it. The bar goes up as in SWI-Prolog (`swi`).

**Which changes the retry takes back.** In `T = f(X), …, nb_linkval(k,T), fail ; nb_getval(k,K),
arg(1,K,Y)` the retry takes `X = a` back, or it does not.
* It does not when the alternative that knew `X` is cut before the store. A machine that drops no
  record undoes it all the same, so a collection before the store can be seen (`collection_seen`),
  and one after it comes too late (`collection_too_late`).
* It does when a store for good comes before that cut (`store_between`). A constant does not count
  (`constant_between`).
* An alternative that is retried again takes back what the stores of its first turn made known
  (`retried_again`). The first retry has to leave a note for this (`note_of_retry`).

**How far the retry may go.** The frontier may go back to the save when no term can be read that was
stored for good since (`frontier_goes_back`), but not when one can (`dangling`). Then it may go back
to the newest store whose term can still be read (`back_to_first_store`), also when an alternative was
retried in between (`back_to_inner_store`). A retry may not undo what was done before this store
(`undo_from_the_store`). A note of a store that never was is wrong (`noted_too_early`).

**What a collection has to keep.**
* `read_is_not_enough`: an alternative that reads neither `T` nor `X` still needs the record of
  `X = a`. In the region this record may go (`read_is_enough_in_region`). Outside it every collector
  has to keep it (`record_has_to_stay`), and not only when the two contents look different
  (`comparison_shows`). That of a location has to stay even when its content is the same now
  (`same_content_has_to_stay`).
* `bar_is_kept`: of the notes the bar has to stay, in the region too.
* `records_go_with_notes`: a record that the notes would not bring back has to go with them.
* `collection_is_no_store`: the numbers go up to the bar, and no higher.
* `oldest_taken_back`: of several records of one variable the oldest stays *of those that would be
  brought back*, not the oldest of all.

**Runs with a collection.** `collected_on_the_way` loses a variable, moves another, drops a record
and keeps one. Then all values move to the first numbers, and the next program goes on
(`collected_and_moved`). In `early_reset` a variable that only the alternative can get at gets its
old content at once, and its record goes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-- Following ends in the machine that decides at the retry when it binds the newer variable to the
older all the time. -/
theorem late_follows_of_downward {rule : Rule F} {ops : List (Op F)}
    (ok : everyFrom Late.step (fun m => downward m.toState) {rule := rule} ops = true) :
    Layered.Follows {rule := rule} ops :=
  late_follows_of_newerToOlder ops (of_everyFrom (P := fun m => NewerToOlder m.toState)
    (fun m => newerToOlder_of_downward m.toState) ok)

/-! ## Which changes the retry takes back -/

/-- `T = f(X), once((X = a ; true)), …`. The variable 0 is `X`, and register 1 holds `T`. -/
def boundOnce : List (Op String) :=
  [.save, .fresh, .build false "f" [some 0], .save, const "a", .bind 0 2, .cut 1]

/-- `…, nb_linkval(k,T), fail ; nb_getval(k,K), arg(1,K,Y)`, and what is `Y`? -/
def thenLinked : List (Op String) := [.put 1 1, .retry, .get 1, .arg 0 0, .look 1]

/-- **A collection can be seen.** The alternative of `once/1` knew `X`, so `X = a` has a record. After
the cut this serves no alternative. If it is dropped before the store, `Y` is `a`. A machine that
decides at the retry gives the same, for no alternative that knew `X` is open at the store. But a
machine that drops nothing and undoes every record makes `Y` free. -/
theorem collection_seen :
    (Machine.outs {rule := swi} (boundOnce ++ thenLinked)).getLast? = some .free ∧
    (Machine.tidiedOuts {rule := swi} (boundOnce ++ thenLinked)).getLast? = some (.term "a" 0) ∧
    (Late.outs {rule := swi} (boundOnce ++ thenLinked)).getLast? = some (.term "a" 0) :=
  ⟨rfl, rfl, rfl⟩

/-- `T = f(X), once((X = a, nb_linkval(j,S) ; true)), …`, where `S` is built from the functor `g` and
the arguments `args`. Register 3 holds the constant `b`. -/
def storedInside (g : String) (args : List (Option ℕ)) : List (Op String) :=
  boundOnce.take 6 ++ [const "b", .build false g args, .put 0 4, .cut 1]

/-- **With a store for good before the cut** `Y` is free in all three: `S = g(b)`. At this store the
alternative that knew `X` is open. -/
theorem store_between :
    let ops := storedInside "g" [some 3] ++ thenLinked
    (Machine.outs {rule := swi} ops).getLast? = some .free ∧
    (Machine.tidiedOuts {rule := swi} ops).getLast? = some .free ∧
    (Late.outs {rule := swi} ops).getLast? = some .free := ⟨rfl, rfl, rfl⟩

/-- **But not with a constant**, `S = 0`: this store does not raise the bar. -/
theorem constant_between :
    let ops := storedInside "0" [] ++ thenLinked
    (Machine.tidiedOuts {rule := swi} ops).getLast? = some (.term "a" 0) ∧
    (Late.outs {rule := swi} ops).getLast? = some (.term "a" 0) := ⟨rfl, rfl⟩

/-- **A collection after the store comes too late.** At the store of `T` the machine that drops
nothing still has the record of `X = a`, and `X` lies below the new bar. So the record serves the
outer alternative from then on. In the machine that decides at the retry it does not, also when
another store for good, `nb_linkval(j,g(b))`, comes between the cut and that of `T`. For the change was
made before these stores, and by then the alternative that knew `X` was cut. -/
theorem collection_too_late :
    let start : Machine String := {rule := swi}
    let asked : List (Op String) := thenLinked.drop 1
    let stored : List (Op String) := boundOnce ++ [const "b", .build false "g" [some 3], .put 0 4]
    ((start.after boundOnce).tidied.outs (.put 1 1 :: asked)).getLast? = some (.term "a" 0) ∧
    ((start.after (boundOnce ++ [.put 1 1])).tidied.outs asked).getLast? = some .free ∧
    (Late.outs {rule := swi} (stored ++ thenLinked)).getLast? = some (.term "a" 0) :=
  ⟨rfl, rfl, rfl⟩

/-- `T = f(X), once(( member(N,[1,2]), ( N == 1 -> Z = b, …, fail ; X = a ) )), …` with an older `Z`.
In the place of the dots comes `stored`. Register 3 holds `b` there. -/
def twice (stored : List (Op String)) : List (Op String) :=
  [.save, .fresh, .build false "f" [some 0], .fresh, .save, const "b", .bind 2 3] ++ stored ++
    [.retry, const "a", .bind 0 3]

/-- **What the first turn stores for good counts for the second.** With `nb_linkval(j,g(b))` in the
first turn `X` was there at a store for good before `X = a`, so `Y` is free. Without it `Y` is `a`. -/
theorem retried_again :
    (Late.outs {rule := swi} (twice [.build false "g" [some 3], .put 0 4] ++ thenLinked)).getLast? =
      some .free ∧
    (Late.outs {rule := swi} (twice [] ++ thenLinked)).getLast? = some (.term "a" 0) := ⟨rfl, rfl⟩

/-- `once(( member(N,[1,2]), ( N == 1 -> Z = b, nb_linkval(j,g(X)), fail ; …` with an older `Z`. The
variable 1 is `X`. It is newer than the alternative, and stays because it is stored for good. -/
def linkedInTurn : List (Op String) :=
  [.save, .fresh, .save, const "b", .bind 0 1, .fresh, .build false "g" [some 2], .put 0 3, .retry]

/-- **The first retry has to leave a note.** The goal goes on with `nb_getval(j,S), arg(1,S,X), X = a
) )), nb_linkval(k,S), fail ; nb_getval(k,K), arg(1,K,Y)`. The number of the inner alternative does
not say that `X` was there at a store for good, and the note of this store stands above the mark. The
newest note, the one of the retry, says it. Without it `Y` would be `a`. -/
theorem note_of_retry :
    let m : Late String := Late.after {rule := swi} linkedInTurn
    let rest := [.get 0, .arg 1 0, const "a", .bind 2 3, .put 1 1, .retry, .get 1, .arg 0 0, .look 1]
    m.notes = [(0, 2), (0, 1), (0, 0)] ∧ (m.outs rest).getLast? = some .free ∧
    ({m with notes := m.notes.tail}.outs rest).getLast? = some (.term "a" 0) := ⟨rfl, rfl, rfl⟩

/-! ## How far the retry may go -/

/-- When the registers, the kept values and the first `n` variables mention no other variables, no
others are read. -/
theorem reads_below {c : State F} {n : ℕ}
    (kept : ∀ k r, c.kept k = some r → r.Within (· < n) fun _ => True)
    (regs : ∀ r ∈ c.regs, r.Within (· < n) fun _ => True)
    (store : ∀ v r, v < n → c.heap.store v = some r → r.Within (· < n) fun _ => True) :
    ∀ v, Reads c (.var v) → v < n := by
  have below {r : Ref F} {v : ℕ} (mentions : r.Within (· < n) fun _ => True)
      (reaches : Reaches c.heap.store r (.var v)) : v < n := by
    cases reaches.within store mentions with
    | var lt => exact lt
  rintro v (⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩)
  · exact below (regs r mem) reaches
  · exact below (kept k r found) reaches

/-- When no alternative is open, a program can get at no more than it reads itself. -/
theorem reads_of_idle {m : Late F} (idle : m.live = []) {j v : ℕ} (got : m.layered.InReach j v) :
    Reads m.toState (.var v) := by
  have none : m.layered.layers = [] := by
    show layersOf _ _ _ m.live _ = []
    rw [idle]
    rfl
  cases got with
  | reads _ read =>
    rw [none] at read
    exact read
  | linked _ at_j =>
    rw [none] at at_j
    cases at_j

/-- So after the last retry it can get at the first `n` variables only, when the registers of the
alternative, the kept values and these variables mention no others. -/
theorem below_of_last {m : Late F} {n : ℕ} {e : Choice F} (last : m.live = [e])
    (kept : ∀ k r, m.kept k = some r → r.Within (· < n) fun _ => True)
    (regs : ∀ r ∈ e.regs, r.Within (· < n) fun _ => True)
    (store : ∀ v r, v < n → (m.step .retry).heap.store v = some r →
      r.Within (· < n) fun _ => True) :
    ∀ j v, (m.step .retry).layered.InReach j v → v < n := by
  obtain ⟨⟨⟨_, _, _, _, _, _⟩, _, _, _⟩, _⟩ := m
  cases last
  exact fun _ v got => reads_below (c := (Late.step _ .retry).toState) kept regs store v
    (reads_of_idle (m := Late.step _ .retry) rfl got)

/-- More than `n` alternatives are open all through the program. -/
theorem opened_of {m : Late F} {n : ℕ} {ops : List (Op F)}
    (ok : everyFrom Late.step (fun m _ => decide (n < m.live.length)) m ops = true)
    (last : n < (m.after ops).live.length) :
    ∀ first last, ops = first ++ last → n < (m.after first).live.length := by
  intro first last' split
  cases last' with
  | nil =>
    rw [List.append_nil] at split
    exact split ▸ last
  | cons op rest =>
    exact of_everyFrom (P := fun (m : Late F) _ => n < m.live.length) (fun _ _ => of_decide_eq_true)
      ok first op rest split

/-- The program assigns only the variables of `vs` for good. -/
theorem assigns_only {m : Late F} (vs : List ℕ) {ops : List (Op F)}
    (ok : everyFrom Late.step (fun m op => match written m.toState op with
      | some (v, false) => vs.contains v
      | _ => true) m ops = true) :
    ∀ first op last v, ops = first ++ op :: last →
      written (m.after first).toState op = some (v, false) → v ∈ vs :=
  fun first op last v split => of_everyFrom
    (P := fun (m : Late F) op => written m.toState op = some (v, false) → v ∈ vs)
    (fun m op ok wrote => by rw [wrote] at ok; exact List.contains_iff_mem.1 ok) ok first op last split

/-- In a run from the start all that a reader can get at is allocated, if following ends. -/
theorem allocated_after {rule : Rule F} {ops : List (Op F)}
    (ends : Layered.Follows {rule := rule} ops) :
    (Late.after {rule := rule} ops).layered.Allocated :=
  (late_run_outs rule (.of_run {rule := rule} ops []) (by rwa [List.append_nil])).2.2

/-- `( T = f(X), nb_linkval(k,T), nb_setval(k,0), …`, the machine right after the save. -/
def justSaved : Late String := Late.after {rule := swi} [.save]

/-- The rest of this goal. -/
def overwriting : List (Op String) :=
  [.fresh, .build false "f" [some 0], .put 1 1, .build false "0" [], .put 1 2]

/-- **The frontier may go back to the save when no term can be read that was stored for good since.**
A machine that goes by the bar alone keeps the variable `X`, though nobody can get at it. The other
one gives the same outputs in every program. -/
theorem frontier_goes_back :
    let m := justSaved.after overwriting
    ((m.step .retry).next = 1 ∧ (m.retryFrom 0 0).next = 0) ∧ (m.retryFrom 0 0).Noted ∧
    ∀ rest, Layered.Follows {rule := swi} ([.save] ++ (overwriting ++ .retry :: rest)) →
      (m.retryFrom 0 0).outs rest = (m.step .retry).outs rest := by
  have unread : justSaved.Unread overwriting :=
    ⟨fun
      | 0, _, found => .inl found
      | 1, _, found => .inr (Option.some.inj found ▸ rfl)
      | _ + 2, _, found => .inl found,
    fun first op last v split wrote => nomatch assigns_only [] rfl first op last v split wrote⟩
  obtain ⟨noted, same⟩ := Late.Noted.retryFrom_unread (m₀ := justSaved) (ops := overwriting)
    (.after .empty _) (allocated_after (late_follows_of_downward rfl)) (e := ⟨0, []⟩) (older := [])
    (own := 0) (owns := []) rfl rfl (opened_of rfl Nat.zero_lt_one) unread (.inl (Nat.le_refl 0))
  exact ⟨⟨rfl, rfl⟩, noted, fun rest ends => same rest
    (Late.layered_after .empty [.save] ▸ (Layered.follows_append.1 ends).2)⟩

/-- `( T = f(X), X = a, nb_linkval(k,T), …`. -/
def linkedFirst : List (Op String) :=
  [.save, .fresh, .build false "f" [some 0], const "a", .bind 0 2, .put 0 1]

/-- The machine right after this store. The store stands at the place 1 of the log, and the frontier
there is 1. -/
def atStore : Late String := Late.after {rule := swi} linkedFirst

/-- `…, S = g(Y), Y = a, nb_linkval(j,S), nb_setval(j,0), U = h(_), nb_linkarg(1,U,S), …`. -/
def lostSince : List (Op String) :=
  [.fresh, .build false "g" [some 3], .bind 3 2, .put 1 4, .build false "0" [], .put 1 5,
    .build true "h" [none], .assign false 7 0 (some 4)]

/-- **And it may go back to the newest store for good that can still be read.** `S` was stored for
good twice since. The global variable holds something else now, and after the retry nobody can get at
`U`. So the retry undoes everything from the store of `T` on, and the frontier goes back to where it
was there. A machine that goes by the bar alone keeps two more variables. -/
theorem back_to_first_store :
    let m := atStore.after lostSince
    ((m.step .retry).next = 3 ∧ (m.retryFrom 1 1).next = 1) ∧ (m.retryFrom 1 1).Noted ∧
    (m.retryFrom 1 1).outs [.get 0, .arg 0 0, .look 1] = [.ok, .ok, .term "a" 0] ∧
    ∀ rest, Layered.Follows {rule := swi} (linkedFirst ++ (lostSince ++ .retry :: rest)) →
      (m.retryFrom 1 1).outs rest = (m.step .retry).outs rest := by
  have at0 : ((atStore.after lostSince).step .retry).heap.store 0 = some (.located "a" []) := rfl
  -- After the retry only `X` can be got at.
  have only := below_of_last (m := atStore.after lostSince) (n := 1) (e := ⟨0, []⟩) rfl (fun
      | 0, _, found => Option.some.inj found ▸
        .shared (List.forall_mem_singleton.2 (.var Nat.zero_lt_one))
      | 1, _, found => Option.some.inj found ▸ .shared nofun) nofun fun v r lt found => by
    obtain rfl := Nat.lt_one_iff.1 lt
    exact Option.some.inj (at0.symm.trans found) ▸ .located nofun
  have unread : atStore.Unread lostSince :=
    ⟨fun
      | 0, _, found => .inl found
      | 1, _, found => .inr (Option.some.inj found ▸ rfl)
      | _ + 2, _, found => .inl found,
    fun first op last v split wrote => .inl fun j got => by
      cases List.mem_singleton.1 (assigns_only [2] rfl first op last v split wrote)
      exact absurd (only j 2 got) (by decide)⟩
  obtain ⟨noted, same⟩ := Late.Noted.retryFrom_unread (m₀ := atStore) (ops := lostSince)
    (.after .empty _) (allocated_after (late_follows_of_downward rfl)) (e := ⟨0, []⟩) (older := [])
    (own := 0) (owns := []) rfl rfl (opened_of rfl Nat.zero_lt_one) unread (.inl (Nat.le_refl 1))
  exact ⟨⟨rfl, rfl⟩, noted, rfl, fun rest ends => same rest
    (Late.layered_after .empty linkedFirst ▸ (Layered.follows_append.1 ends).2)⟩

/-- `( ( T = f(X), X = a, nb_linkval(k,T), …`, right after the store. -/
def atInnerStore : Late String := Late.after {rule := swi} (.save :: linkedFirst)

/-- `…, S = g(Y), nb_linkval(j,S), fail ; true ), nb_setval(j,0), …`. -/
def turnEnds : List (Op String) :=
  [.fresh, .build false "g" [some 3], .put 1 4, .retry, .build false "0" [], .put 1 0]

/-- **The store may have been made under a newer alternative that was retried since.** `T` can still
be read, and `S` can not. The retry of the inner alternative took the note of the store of `T` away,
and no note is left with its number. Still the outer one may put the frontier back to where it was at
this store. -/
theorem back_to_inner_store :
    let m := atInnerStore.after turnEnds
    (∀ n ∈ m.notes, n.2 ≠ atInnerStore.bar) ∧
    ((m.step .retry).next = 2 ∧ (m.retryFrom 1 1).next = 1) ∧ (m.retryFrom 1 1).Noted ∧
    (m.retryFrom 1 1).outs [.get 0, .arg 0 0, .look 1] = [.ok, .ok, .term "a" 0] ∧
    ∀ rest, Layered.Follows {rule := swi} (.save :: linkedFirst ++ (turnEnds ++ .retry :: rest)) →
      (m.retryFrom 1 1).outs rest = (m.step .retry).outs rest := by
  have unread : atInnerStore.Unread turnEnds :=
    ⟨fun
      | 0, _, found => .inl found
      | 1, _, found => .inr (Option.some.inj found ▸ rfl)
      | _ + 2, _, found => .inl found,
    fun first op last v split wrote => nomatch assigns_only [] rfl first op last v split wrote⟩
  obtain ⟨noted, same⟩ := Late.Noted.retryFrom_unread (m₀ := atInnerStore) (ops := turnEnds)
    (.after .empty _) (allocated_after (late_follows_of_downward rfl)) (e := ⟨0, []⟩) (older := [])
    (own := 0) (owns := []) rfl rfl (opened_of rfl Nat.zero_lt_one) unread (.inl (Nat.le_refl 1))
  exact ⟨by decide, ⟨rfl, rfl⟩, noted, rfl, fun rest ends => same rest
    (Late.layered_after .empty (.save :: linkedFirst) ▸ (Layered.follows_append.1 ends).2)⟩

/-- **But no further than to a store that can be read**: `T = f(X), nb_linkval(k,T), fail`. If the next
new variable gets the number of `X`, the two are one. -/
theorem dangling :
    let ops : List (Op String) := [.fresh, .build false "f" [some 0], .put 1 1]
    let m := justSaved.after ops
    let rest := [.fresh, .get 1, .arg 1 0, .same 0 2]
    ¬ justSaved.Unread ops ∧ (m.step .retry).outs rest = [.ok, .ok, .ok, .no] ∧
    (m.retryFrom 0 0).outs rest = [.ok, .ok, .ok, .ok] :=
  ⟨fun unread => (unread.kept 1 (.shared "f" [.var 0]) rfl).elim nofun nofun, rfl, rfl⟩

/-- **A retry may undo everything from the newest store for good on, and no more.** In
`T = f(X), X = a, nb_linkval(k,T), fail` the store stands at the place 1 of the log. A retry that
undoes everything from the save on makes `Y` free. -/
theorem undo_from_the_store :
    let m : Late String := Late.after {rule := swi}
      [.save, .fresh, .build false "f" [some 0], const "a", .bind 0 2, .put 1 1]
    let rest := [.get 1, .arg 0 0, .look 1]
    m.notes = [(1, 1), (0, 0)] ∧ (m.step .retry).outs rest = [.ok, .ok, .term "a" 0] ∧
    (m.retryFrom 1 1).outs rest = [.ok, .ok, .term "a" 0] ∧
    (m.retryFrom 0 1).outs rest = [.ok, .ok, .free] := ⟨rfl, rfl, rfl, rfl⟩

/-- **A note of a store that never was is wrong.** In `T = f(X), ( fail ; true ), X = a,
nb_linkval(k,T), fail` nothing is stored for good before the first retry. This leaves the bar at its
mark, which is 0. If it left the frontier there, as after a store for good, `X` would count as known,
and `Y` would be free. -/
theorem noted_too_early :
    let m : Late String :=
      Late.after {rule := swi} [.save, .fresh, .build false "f" [some 0], .save, .retry]
    let rest := [const "a", .bind 0 2] ++ thenLinked
    m.notes = [(0, 0)] ∧ m.next = 1 ∧ (m.outs rest).getLast? = some (.term "a" 0) ∧
    ({m with notes := (0, 1) :: m.notes}.outs rest).getLast? = some .free := ⟨rfl, rfl, rfl, rfl⟩

/-! ## What a collection has to keep -/

/-- A term that leads to nothing. -/
def nothing : Ref String := .shared "0" []

/-- The machine when each alternative has forgotten its registers. -/
def forgetting (m : Late String) : Late String :=
  {m with live := m.live.map fun e => {e with regs := e.regs.map fun _ => nothing}}

theorem forgetting_forgotten (m : Late String) :
    Forgotten (fun _ => False, m.live.map fun e => (· < e.regs.length)) m.toState
      (forgetting m).toState := by
  refine .intro ⟨rfl, fun _ => .inl rfl⟩ ?_
  show ForgotLater _ m.live (m.live.map _)
  induction m.live with
  | nil => exact .nil
  | cons e live ih =>
    refine .cons ⟨(List.length_map _).symm, fun x => ?_⟩ ih
    rw [List.getElem?_map]
    cases at_x : e.regs[x]? with
    | none => exact .inl rfl
    | some r =>
      exact .inr ⟨(List.getElem?_eq_some_iff.1 at_x).1, fun _ eq => Option.some.inj eq ▸ rfl⟩

theorem forgetting_noted (ops : List (Op String)) :
    (forgetting (Late.after {rule := swi} ops)).Noted :=
  Late.Noted.forgotten (.after .empty ops) (forgetting_forgotten _)

/-- `T = f(X), ( X = a, …`. -/
def bindInside : List (Op String) :=
  [.save, .fresh, .build false "f" [some 0], .save, const "a", .bind 0 2]

/-- The machine then. -/
def boundInside : Late String := Late.after {rule := swi} bindInside

/-- The same when the inner alternative has forgotten `X` and `T`. -/
def forgetful : Late String := forgetting boundInside

/-- And without the record of `X = a`. -/
def withoutRecord : Late String := {forgetful with heap := ⟨forgetful.heap.store, []⟩}

theorem forgetful_reads : ∀ v, Reads forgetful.toState (.var v) → v < 1 := by
  refine reads_below nofun (List.forall_mem_cons.2 ⟨.var Nat.zero_lt_one,
    List.forall_mem_cons.2 ⟨.shared (List.forall_mem_singleton.2 (.var Nat.zero_lt_one)),
      List.forall_mem_singleton.2 (.located nofun)⟩⟩) fun v r lt found => ?_
  obtain rfl := Nat.lt_one_iff.1 lt
  cases (show some (Ref.located "a" []) = some r from found)
  exact .located nofun

/-- **By reading alone this record may go**, for the alternative reads nothing. -/
theorem withoutRecord_collected :
    Collected forgetful.toState withoutRecord.toState (· < 1) id (fun _ => nothing) := by
  have fixed : ∀ r ∈ [nothing, nothing], r.fixed = true :=
    List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩
  have inner : ∀ v, ¬ Reads (forgetful.alternative ⟨0, [nothing, nothing]⟩) (.var v) := by
    rintro v (⟨r, mem, reaches⟩ | ⟨_, _, found, _⟩)
    · exact reaches.not_fixed (fixed r mem)
    · cases found
  have outer : ∀ v, ¬ Reads (forgetful.alternative ⟨0, []⟩) (.var v) :=
    fun v => reads_nothing rfl (fun _ => rfl) _
  refine ⟨sameViews_of_same (c' := withoutRecord.toState) (List.forall_mem_cons.2 ⟨forgetful_reads,
      List.forall_mem_cons.2 ⟨fun v read => (inner v read).elim,
        List.forall_mem_singleton.2 fun v read => (outer v read).elim⟩⟩) rfl
    (.cons ⟨rfl, fun _ _ => rfl⟩ (.cons ⟨rfl, fun v read => (inner v read).elim⟩
      (.cons ⟨rfl, fun v read => (outer v read).elim⟩ .nil)))
    (List.pairwise_of_forall fun _ _ w ⟨record, mem, _⟩ => ?_) (.cons (List.forall_mem_cons.2
      ⟨Nat.le_refl 0, List.forall_mem_singleton.2 (Nat.le_refl 0)⟩)
      (List.pairwise_pair.2 (Nat.le_refl 0))) _, ?_⟩
  · have old : record ∈ ([] : Log String) := List.mem_of_mem_take (List.mem_of_mem_drop mem)
    cases old
  · exact .cons (List.forall_mem_cons.2 ⟨fun _ _ read _ => (inner _ read).elim,
      List.forall_mem_singleton.2 fun _ _ read _ => (outer _ read).elim⟩)
      (List.pairwise_pair.2 fun _ _ read _ => (outer _ read).elim)

/-- **Reading does not decide outside the region.** In
`T = f(X), ( X = a, nb_linkval(k,T), fail ; true ), nb_getval(k,K), arg(1,K,Y)` the alternative never
mentions `X` or `T`, and reads neither. So to a program in the region it is the same whether the
record of `X = a` stands or not (`Collected`). But this program makes the alternative read `X`, and
`X` is older than the alternative. With the record `Y` is free, without it `Y` is `a`. The
alternative can get at `X` (`Gets`), and so the record has to stay. -/
theorem read_is_not_enough :
    let gone : Gone := (fun _ => False, [(· < 2), (· < 0)])
    let rest : List (Op String) := [.put 1 1, .retry, .get 1, .arg 2 0, .look 3]
    (Spares gone rest ∧ Forgotten gone boundInside.toState forgetful.toState) ∧
    Collected forgetful.toState withoutRecord.toState (· < 1) id (fun _ => nothing) ∧
    Gets forgetful.bar forgetful.toState.view forgetful.layered.layers 1 0 ∧
    (forgetful.outs rest).getLast? = some .free ∧
    (withoutRecord.outs rest).getLast? = some (.term "a" 0) :=
  ⟨⟨⟨fun _ _ => id, nofun, nofun, List.forall_mem_singleton.2 (show ¬ 2 < 2 by decide),
      List.forall_mem_singleton.2 (show ¬ 3 < 2 by decide), trivial⟩,
      forgetting_forgotten boundInside⟩, withoutRecord_collected,
    .linked (j := 0) (u := 0) (.reads (Nat.zero_le _) (.inl ⟨.var 0, .head _, .here⟩)) rfl
      (show 0 < 1 by decide) .here, rfl, rfl⟩

/-- **In the region it does.** `T = f(X), ( X = a, …, nb_setval(k,c), fail ; nb_getval(k,K) )` stores
only a constant for good. A collector that goes by reading drops the record on the way, and the
program gives the same outputs. -/
theorem read_is_enough_in_region :
    let rest : List (Op String) := [.look 0, const "c", .put 1 3, .retry, .get 1, .look 2]
    let out := Late.outs {rule := swi} bindInside ++ withoutRecord.outs rest
    Late.Reading {rule := swi} (bindInside ++ rest) out (withoutRecord.after rest) [] ∧
    withoutRecord.outs rest = [.term "a" 0, .ok, .ok, .ok, .ok, .term "c" 0] ∧
    out = outs {} (bindInside ++ rest) := by
  intro rest out
  have spares : Spares (fun _ => False, [(· < 2), (· < 0)]) rest :=
    ⟨fun _ _ => id, nofun, fun _ _ => id, nofun, nofun,
      List.forall_mem_singleton.2 (show ¬ 2 < 2 by decide), trivial⟩
  have run : Late.Reading {rule := swi} (bindInside ++ rest) out (withoutRecord.after rest) [] :=
    .step (.step (.step (.step (.step (.step (.forget spares (forgetting_forgotten boundInside)
      (.collect withoutRecord_collected monotone_id (fun _ _ _ lt => lt) (Nat.le_refl 1)
        (.step (.step (.step (.step (.step (.step .done)))))))))))))
  exact ⟨run, rfl, late_runs_alike swi (storesSettled_of_settles (n := 9) rfl) run⟩

/-- A collection that loses no variable. It keeps the records that `keeps` selects, and starts the
notes anew. -/
def withoutNotes (m : Late String) (keeps : ℕ → Bool) : Late String :=
  m.compact m.heap.store keeps id id id m.next

/-- After such a collection the computation finds the same. It gets at the first `n` variables only,
and the records are of these. -/
theorem findsSame_withoutNotes {m : Late String} {n : ℕ}
    (reads : ∀ v, Reads m.toState (.var v) → v < n) (le : n ≤ m.next)
    (ends : ∀ v, v < n → ∃ l t, Leads m.heap.store (.var v) l t)
    (log : ∀ record ∈ m.heap.log, record.1 < n) (keeps : ℕ → Bool) :
    m.FindsSame 0 (· < n) m.heap.store keeps id id id m.next := by
  have zero : m.layered.reader 0 = m.toState.view := View.reader_zero ..
  have reads : ∀ v, Reads (m.layered.reader 0).state (.var v) → v < n := by
    rw [zero]
    exact reads
  exact {
    places := ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, monotone_id, Nat.le_refl _⟩
    left := fun k record at_k _ => log record (List.mem_of_getElem? at_k)
    allocated := fun v read => by
      have lt := reads v read
      rw [zero]
      exact lt.trans_le le
    ends := fun r read => by
      cases r with
      | var v =>
        obtain ⟨l, t, path⟩ := ends v (reads v read)
        rw [zero]
        exact ⟨l, t, path⟩
      | shared => exact ⟨_, _, .shared⟩
      | located => exact ⟨_, _, .located⟩
    stay := reads
    moved := Late.moved_reads (fun _ _ => rfl) fun _ _ => rfl }

/-- **This record has to stay, whatever the collector does with the others.** The computation has `T`
with the argument `X`. An older alternative would find `X` free, and without the record it finds `a`.
So `Late.Noted.record_stays` applies. -/
theorem record_has_to_stay (keeps : ℕ → Bool)
    (unnoticed : ∀ ops, forgetful.outs ops = (withoutNotes forgetful keeps).outs ops) :
    keeps 0 = true := by
  have same := findsSame_withoutNotes forgetful_reads (Nat.le_refl 1) (fun v lt => by
    obtain rfl := Nat.lt_one_iff.1 lt
    exact ⟨_, _, .bound (show forgetful.heap.store 0 = some (.located "a" []) from rfl) .located⟩)
    (List.forall_mem_singleton.2 Nat.zero_lt_one) keeps
  obtain ⟨k, record, _, at_k, _, keep⟩ := (forgetting_noted _).record_stays same (j := 0) (v := 0)
    (e := ⟨0, [nothing, nothing]⟩) (own := 1) (t := .shared "f" [.var 0])
    (.inl ⟨_, .tail _ (.head _), .here⟩) .shared rfl (Nat.le_refl 0) rfl rfl Nat.zero_lt_one
    (fun untold =>
      have free : outs _ _ = [.ok, .ok, .free] := rfl
      have bound : outs _ _ = [.ok, .ok, .term "a" 0] := rfl
      nomatch (free.symm.trans (untold [.get 0, .arg 0 0, .look 1] (List.forall_mem_cons.2 ⟨.get 0,
        List.forall_mem_cons.2 ⟨.arg 0 0, List.forall_mem_singleton.2 (.look 1)⟩⟩))).trans bound)
    unnoticed
  exact Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 at_k).1 ▸ keep

/-- `T = g(X,Y), ( X = Y, …`, when the alternative has forgotten `T`, `X` and `Y`. -/
def identified : Late String := forgetting (Late.after {rule := swi}
  [.fresh, .fresh, .build false "g" [some 0, some 1], .save, .bind 1 0])

/-- **A content that looks the same has to come back too.** In
`T = g(X,Y), ( X = Y, nb_linkval(k,T), fail ; true ), nb_getval(k,K), arg(1,K,A), arg(2,K,B)` both `A`
and `B` are free, with the record of `X = Y` and without it. But without it they are one variable. -/
theorem comparison_shows :
    let rest := [.put 1 2, .retry, .get 1, .arg 3 0, .arg 3 1, .look 4, .look 5, .same 4 5]
    (identified.outs rest).drop 5 = [.free, .free, .no] ∧
    ((withoutNotes identified fun _ => false).outs rest).drop 5 = [.free, .free, .ok] ∧
    ∀ keeps, (∀ ops, identified.outs ops = (withoutNotes identified keeps).outs ops) →
      keeps 0 = true := by
  refine ⟨rfl, rfl, fun keeps unnoticed => ?_⟩
  by_contra lost
  obtain ⟨keeps, rfl⟩ : ∃ others, keeps = Function.update others 0 false :=
    ⟨keeps, (Function.update_eq_self_iff.2 (Bool.eq_false_iff.2 lost).symm).symm⟩
  have at0 : identified.heap.store 0 = none := rfl
  have at1 : identified.heap.store 1 = some (.var 0) := rfl
  have reads : ∀ v, Reads identified.toState (.var v) → v < 2 := by
    refine reads_below nofun (List.forall_mem_cons.2 ⟨.var Nat.zero_lt_two,
      List.forall_mem_cons.2 ⟨.var Nat.one_lt_two, List.forall_mem_singleton.2 (.shared
        (List.forall_mem_cons.2 ⟨.var Nat.zero_lt_two,
          List.forall_mem_singleton.2 (.var Nat.one_lt_two)⟩))⟩⟩) fun v r lt found => ?_
    match v, lt with
    | 0, _ => cases at0.symm.trans found
    | 1, _ =>
      cases at1.symm.trans found
      exact .var Nat.zero_lt_two
  have same := findsSame_withoutNotes reads (Nat.le_refl 2) (fun v lt => by
    match v, lt with
    | 0, _ => exact ⟨_, _, .free at0⟩
    | 1, _ => exact ⟨_, _, .bound at1 (.free at0)⟩)
    (List.forall_mem_singleton.2 Nat.one_lt_two) (Function.update keeps 0 false)
  obtain ⟨k, record, _, at_k, _, keep⟩ := (forgetting_noted _).record_stays same (j := 0) (v := 1)
    (e := ⟨0, [nothing, nothing, nothing]⟩) (own := 2) (t := .shared "g" [.var 0, .var 1])
    (.inl ⟨_, .tail _ (.tail _ (.head _)), .here⟩) .shared rfl (Nat.le_refl 0) rfl rfl
    Nat.one_lt_two
    (fun untold =>
      have apart : outs _ _ = [.ok, .ok, .ok, .no] := rfl
      have one : outs _ _ = [.ok, .ok, .ok, .ok] := rfl
      nomatch (apart.symm.trans (untold [.get 0, .arg 0 0, .arg 0 1, .same 1 2]
        (List.forall_mem_cons.2 ⟨.get 0, List.forall_mem_cons.2 ⟨.arg 0 0, List.forall_mem_cons.2
          ⟨.arg 0 1, List.forall_mem_singleton.2 (.same 1 2)⟩⟩⟩))).trans one) unnoticed
  exact lost (Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 at_k).1 ▸ keep)

/-- `T = f(a), ( setarg(1,T,a), …`, when the alternative has forgotten `T`. -/
def assignedAgain : Late String := forgetting (Late.after {rule := swi}
  [const "a", .build true "f" [some 0], .save, .assign true 1 0 (some 0)])

/-- **The record of a location has to stay though it says nothing new.** In
`T = f(a), ( setarg(1,T,a), nb_linkval(k,T), nb_setarg(1,T,b), fail ; true ), nb_getval(k,K),
arg(1,K,Y)` the first assignment changes nothing. With its record `Y` is `a`, and without it `Y` is
`b`. So `Late.Noted.location_record_stays` asks for no difference of the contents. -/
theorem same_content_has_to_stay :
    let rest := [.put 1 1, const "b", .assign false 1 0 (some 2), .retry, .get 1, .arg 2 0, .look 3]
    (assignedAgain.outs rest).getLast? = some (.term "a" 0) ∧
    ((withoutNotes assignedAgain fun _ => false).outs rest).getLast? = some (.term "b" 0) ∧
    ∀ keeps, (∀ ops, assignedAgain.outs ops = (withoutNotes assignedAgain keeps).outs ops) →
      keeps 0 = true := by
  refine ⟨rfl, rfl, fun keeps unnoticed => ?_⟩
  have at0 : assignedAgain.heap.store 0 = some (.located "a" []) := rfl
  have reads : ∀ v, Reads assignedAgain.toState (.var v) → v < 1 := by
    refine reads_below nofun (List.forall_mem_cons.2 ⟨.located nofun,
      List.forall_mem_singleton.2 (.located (List.forall_mem_singleton.2
        ⟨Nat.zero_lt_one, trivial⟩))⟩) fun v r lt found => ?_
    obtain rfl := Nat.lt_one_iff.1 lt
    cases at0.symm.trans found
    exact .located nofun
  have same := findsSame_withoutNotes reads (Nat.le_refl 1) (fun v lt => by
    obtain rfl := Nat.lt_one_iff.1 lt
    exact ⟨_, _, .bound at0 .located⟩) (List.forall_mem_singleton.2 Nat.zero_lt_one) keeps
  obtain ⟨k, record, _, at_k, _, keep⟩ := (forgetting_noted _).location_record_stays same (j := 0)
    (v := 0) (e := ⟨0, [nothing, nothing]⟩) (own := 1) (f := "f") (cells := [0])
    (.inl ⟨_, .tail _ (.head _), .here⟩) (.head _) (Nat.le_refl 0)
    ⟨0, _, ⟨rfl, rfl, Nat.le_refl 0, nofun⟩, rfl, rfl, rfl⟩ unnoticed
  exact Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 at_k).1 ▸ keep

/-- **The bar has to be kept.** In `T = f(X), nb_linkval(k,T), …` the number of the alternative goes
up to the bar. If it did not, two things would go wrong. After `X = a, fail` the retry would leave
`X = a`, though `X` was there at a store for good. And it would put the frontier back too far, so that
the next new variable would be `X`. The program is in the region. -/
theorem bar_is_kept :
    let ops := [.fresh, .save, .fresh, .build false "f" [some 1], .put 1 2]
    let m : Late String := Late.after {rule := swi} ops
    let right := withoutNotes m fun _ => false
    let wrong : Late String := {right with own := m.own}
    let bound := [const "a", .bind 1 3, .retry, .get 1, .arg 1 0, .look 2]
    let fresh := [.retry, .fresh, .get 1, .arg 2 0, .same 1 3]
    StoresSettled {} (ops ++ bound) ∧ m.own = [1] ∧ right.own = [2] ∧
    ((m.outs bound).getLast? = some .free ∧ (right.outs bound).getLast? = some .free ∧
      (wrong.outs bound).getLast? = some (.term "a" 0)) ∧
    ((m.outs fresh).getLast? = some .no ∧ (right.outs fresh).getLast? = some .no ∧
      (wrong.outs fresh).getLast? = some .ok) :=
  ⟨storesSettled_of_settles (n := 9) rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **A record that the notes would not bring back goes with them.** In
`T = f(X), X = a, nb_linkval(k,T), fail` no alternative knew `X`, so `X = a` stays. The number goes up
to the bar at the collection, and `X` lies below it. If the record were still there, the retry would
take the change back. -/
theorem records_go_with_notes :
    let m : Late String := Late.after {rule := swi}
      [.save, .fresh, .build false "f" [some 0], const "a", .bind 0 2, .put 1 1]
    let rest := [.retry, .get 1, .arg 0 0, .look 1]
    (m.outs rest).getLast? = some (.term "a" 0) ∧
    ((withoutNotes m fun _ => false).outs rest).getLast? = some (.term "a" 0) ∧
    ((withoutNotes m fun _ => true).outs rest).getLast? = some .free := ⟨rfl, rfl, rfl⟩

/-- **A collection is no store.** It comes after `T = f(X)` here, and then `X = a, nb_linkval(k,T),
fail`. The number of the alternative goes up to the bar, which is 0. If it went up to the frontier,
`X` would count as known to the alternative. -/
theorem collection_is_no_store :
    let m : Late String := Late.after {rule := swi} [.save, .fresh, .build false "f" [some 0]]
    let right := withoutNotes m fun _ => false
    let wrong : Late String := {right with own := m.own.map fun _ => m.next}
    let rest := [const "a", .bind 0 2] ++ thenLinked
    (m.outs rest).getLast? = some (.term "a" 0) ∧ (right.outs rest).getLast? = some (.term "a" 0) ∧
    (wrong.outs rest).getLast? = some .free := ⟨rfl, rfl, rfl⟩

/-- **The oldest record is the oldest of those that would be brought back.** In
`T = f(_), setarg(1,T,a), nb_linkval(k,T), setarg(1,T,b), fail` there are two records of one location.
The first change was made before the store, and stays. The retry brings `a` back. So the second record
is the one to keep. When both would be brought back, it is the first: `T = f(_), ( setarg(1,T,a),
setarg(1,T,b), fail ; true ), arg(1,T,Y)`. -/
theorem oldest_taken_back :
    let stored : Late String := Late.after {rule := swi} [.save, .build true "f" [none], const "a",
      .assign true 1 0 (some 2), .put 1 1, const "b", .assign true 1 0 (some 3)]
    let known : Late String := Late.after {rule := swi} [.build true "f" [none], .save, const "a",
      .assign true 1 0 (some 2), const "b", .assign true 1 0 (some 3)]
    let get := [.retry, .get 1, .arg 0 0, .look 1]
    let look := [.retry, .arg 1 0, .look 2]
    ((stored.outs get).getLast? = some (.term "a" 0) ∧
      ((withoutNotes stored (· == 1)).outs get).getLast? = some (.term "a" 0) ∧
      ((withoutNotes stored (· == 0)).outs get).getLast? = some .free) ∧
    (known.outs look).getLast? = some .free ∧
    ((withoutNotes known (· == 0)).outs look).getLast? = some .free ∧
    ((withoutNotes known (· == 1)).outs look).getLast? = some (.term "a" 0) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-! ## Runs with a collection -/

/-- `( ( nb_linkval(k,g(_)), fail ; true ), T = f(Y), Y = a, nb_linkval(k,T), X = a, …`, where `X` is
older than the alternatives. The variable 0 is `X`, 1 is the argument of `g`, and 2 is `Y`. -/
def untilCollection : List (Op String) :=
  [.fresh, .save, .save, .fresh, .build false "g" [some 1], .put 1 2, .retry, .fresh,
    .build false "f" [some 1], const "a", .bind 1 3, .put 1 2, .bind 0 3]

/-- The machine before the collection. -/
def beforeCollection : Late String := Late.after {rule := swi} untilCollection

/-- And after it. The variables 0 and 2 stay, and get the numbers 0 and 1. Of the two records the
second one stays. -/
def afterCollection : Late String :=
  beforeCollection.compact beforeCollection.heap.store (· == 1) (fun v => (v + 1) / 2) (2 * ·)
    (fun v => (v + 1) / 2) 2

/-- `…, fail ; nb_getval(k,K), arg(1,K,A)`, and what are `X` and `A`? -/
def fromCollection : List (Op String) := [.retry, .look 0, .get 1, .arg 1 0, .look 2]

/-- **A collection on the way.** The argument of `g` is garbage, since the global variable has another
value now, and `Y` moves to its place. The record of `Y = a` goes, because the notes would not bring
it back. That of `X = a` stays. The number of the alternative goes up to the bar and is moved, and the
notes go. The program goes on as it would have: `X` is free after the retry, and `A` is `a`. -/
theorem collected_on_the_way :
    (beforeCollection.next = 3 ∧ beforeCollection.heap.log = [⟨2, none⟩, ⟨0, none⟩] ∧
      beforeCollection.own = [1] ∧ beforeCollection.bar = 3 ∧
      beforeCollection.notes = [(1, 3), (0, 1), (0, 2), (0, 2), (0, 1), (0, 1)]) ∧
    (afterCollection.next = 2 ∧ afterCollection.heap.log = [⟨0, none⟩] ∧
      afterCollection.own = [2] ∧ afterCollection.bar = 0 ∧ afterCollection.notes = []) ∧
    Late.Run {rule := swi} (untilCollection ++ fromCollection)
      (Late.outs {rule := swi} untilCollection ++ afterCollection.outs fromCollection)
      (afterCollection.after fromCollection) [] ∧
    afterCollection.outs fromCollection = [.ok, .free, .ok, .ok, .term "a" 0] ∧
    Late.outs {rule := swi} untilCollection ++ afterCollection.outs fromCollection =
      Machine.tidiedOuts {rule := swi} (untilCollection ++ fromCollection) := by
  have regs : beforeCollection.regs =
      [.var 0, .var 2, .shared "f" [.var 2], .located "a" []] := rfl
  have live : beforeCollection.live = [⟨0, [.var 0]⟩] := rfl
  have kept : beforeCollection.kept = Function.update (Function.update (fun _ => none) 1
      (some (.shared "g" [.var 1]))) 1 (some (.shared "f" [.var 2])) := rfl
  have atX : beforeCollection.heap.store 0 = some (.located "a" []) := rfl
  have atY : beforeCollection.heap.store 2 = some (.located "a" []) := rfl
  have before : beforeCollection.next = 3 ∧ beforeCollection.heap.log = [⟨2, none⟩, ⟨0, none⟩] ∧
      beforeCollection.own = [1] ∧ beforeCollection.bar = 3 ∧
      beforeCollection.notes = [(1, 3), (0, 1), (0, 2), (0, 2), (0, 1), (0, 1)] :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ⟨frontier, log, own, _, notes⟩ := before
  have noted : beforeCollection.Noted := .after .empty untilCollection
  let stays : ℕ → Bool := fun v => decide (v = 0 ∨ v = 2)
  have constant : (Ref.located "a" [] : Ref String).Within (stays · = true) (stays · = true) :=
    .located nofun
  have linked : (Ref.shared "f" [.var 2] : Ref String).Within (stays · = true) (stays · = true) :=
    .shared (List.forall_mem_singleton.2 (.var rfl))
  have marked : Marked beforeCollection.toState stays := by
    refine ⟨regs ▸ ?_, live ▸ ?_, fun k r found => ?_, fun v r stay found => ?_, log ▸ ?_⟩
    · exact List.forall_mem_cons.2 ⟨.var rfl, List.forall_mem_cons.2 ⟨.var rfl,
        List.forall_mem_cons.2 ⟨linked, List.forall_mem_singleton.2 constant⟩⟩⟩
    · exact List.forall_mem_singleton.2 (List.forall_mem_singleton.2 (.var rfl))
    · rw [kept] at found
      by_cases here : k = 1
      · subst here
        rw [Function.update_self] at found
        exact Option.some.inj found ▸ linked
      · rw [Function.update_of_ne here, Function.update_of_ne here] at found
        cases found
    · rcases of_decide_eq_true stay with rfl | rfl
      · exact Option.some.inj (atX.symm.trans found) ▸ constant
      · exact Option.some.inj (atY.symm.trans found) ▸ constant
    · exact List.forall_mem_cons.2 ⟨fun _ _ no => (nomatch no),
        List.forall_mem_singleton.2 fun _ _ no => (nomatch no)⟩
  -- There is one alternative.
  have only : ∀ {i j : ℕ} {e : Choice String} {b : ℕ},
      Belongs beforeCollection.live beforeCollection.own i j e b →
      e = ⟨0, [.var 0]⟩ ∧ b = 1 := fun {_ j _ _} belongs => by
    rw [live, own] at belongs
    match j, belongs with
    | 0, belongs =>
      exact ⟨(Option.some.inj belongs.which).symm, (Option.some.inj belongs.number).symm⟩
    | _ + 1, belongs => exact nomatch belongs.which
  have enough : beforeCollection.toMachine.Suffices (takenBack beforeCollection.notes)
      (stays · = true) (fun _ v => stays v = true) (fun _ => 0) beforeCollection.heap.store
      (· == 1) := by
    rw [notes]
    refine .of_marked marked (fun i j e b record belongs at_i keep => ?_)
      fun i j e b record belongs at_i _ taken _ => ?_
    · obtain ⟨rfl, rfl⟩ := only belongs
      obtain rfl := eq_of_beq keep
      rw [log] at at_i
      cases at_i
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := only belongs
      rw [log] at at_i
      match i, at_i with
      | 0, rfl => exact taken
      | 1, _ => rfl
  have places : Places (stays · = true) (fun v => (v + 1) / 2) (2 * ·) (fun v => (v + 1) / 2)
      beforeCollection.next 2 := by
    refine ⟨fun v stay => ?_, fun v stay b => ?_, fun a b le => ?_, frontier ▸ Nat.le_refl 2⟩
    · rcases of_decide_eq_true stay with rfl | rfl <;> rfl
    · rcases of_decide_eq_true stay with rfl | rfl <;> omega
    · exact Nat.div_le_div_right (Nat.add_le_add_right le 1)
  obtain ⟨collected, noted'⟩ := noted.compact enough places
  have run : Late.Run {rule := swi} (untilCollection ++ fromCollection)
      (Late.outs {rule := swi} untilCollection ++ afterCollection.outs fromCollection)
      (afterCollection.after fromCollection) [] :=
    (Late.Run.of_run {rule := swi} untilCollection fromCollection).trans
      (.collect collected noted' (.of_run afterCollection fromCollection []))
  have same := (late_run_outs swi run (late_follows_of_downward rfl)).1
  rw [Late.outs, List.append_nil] at same
  exact ⟨before, ⟨rfl, rfl, rfl, rfl, rfl⟩, run, rfl, same⟩

/-- The next program: `nb_getval(k,K), arg(1,K,A)`, and what is `A`? -/
def nextProgram : List (Op String) := [.get 1, .arg 0 0, .look 1]

/-- **And the next program goes on**, after all values have moved to the first numbers. The first one
is collected in the middle, as above. In the second `A` is still `a`. -/
theorem collected_and_moved :
    ∃ out, Late.Queries {rule := swi} [untilCollection ++ fromCollection, nextProgram]
        [Late.outs {rule := swi} untilCollection ++ afterCollection.outs fromCollection, out] ∧
      out = [.ok, .ok, .term "a" 0] := by
  have run := collected_on_the_way.2.2.1
  have downward {m : Late String} {ops : List (Op String)}
      (ok : everyFrom Late.step (fun m => downward m.toState) m ops = true) :=
    of_everyFrom (P := fun m : Late String => NewerToOlder m.toState)
      (fun m => newerToOlder_of_downward m.toState) ok
  have ends := late_follows_in_turn (rule := swi)
    (programs := [untilCollection ++ fromCollection, nextProgram])
    ⟨downward rfl, downward rfl, trivial⟩
  have next := (Late.Renumbered.empty swi).run run ends.1
  have session : Late.Queries {rule := swi} [untilCollection ++ fromCollection, nextProgram] _ :=
    .query run (.query (next.2.run_dense nextProgram) .done)
  refine ⟨_, session, ?_⟩
  exact (List.cons.inj (List.cons.inj (late_queries_unnoticed session ends)).2).1.trans rfl

/-- `( X = a, …`, when the rest of the branch does not mention `X`. The computation has forgotten its
registers. -/
def unmentioned : Late String :=
  {Late.after {rule := swi} [.fresh, .save, const "a", .bind 0 1] with regs := [nothing, nothing]}

/-- **Early reset.** Only the alternative can get at `X`. So the collector makes `X` free at once, and
the record goes. After `fail` `X` is free, as it would have been. -/
theorem early_reset :
    let m : Late String := Late.after {rule := swi} [.fresh, .save, const "a", .bind 0 1]
    let m' := unmentioned.compact (fun _ => none) (fun _ => false) id id id 1
    (m.heap.store 0 = some (.located "a" []) ∧ m.heap.log.length = 1) ∧
    (m'.heap.store 0 = none ∧ m'.heap.log = []) ∧
    m.Run [.retry, .look 0] [.ok, .free] (m'.after [.retry, .look 0]) [] := by
  intro m m'
  let gone : Gone := ((· < 2), [fun _ => False])
  have fixed : ∀ r ∈ [nothing, nothing], r.fixed = true :=
    List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩
  have spares : Spares gone ([.retry, .look 0] : List (Op String)) :=
    ⟨nofun, List.forall_mem_singleton.2 id, trivial⟩
  have forgotten : Forgotten gone m.toState unmentioned.toState :=
    .intro (live' := m.live) ⟨rfl, fun
      | 0 => .inr ⟨Nat.zero_lt_two, fun r eq => fixed r (List.mem_of_getElem? eq)⟩
      | 1 => .inr ⟨Nat.one_lt_two, fun r eq => fixed r (List.mem_of_getElem? eq)⟩
      | _ + 2 => .inl rfl⟩ (.cons ⟨rfl, fun _ => .inl rfl⟩ .nil)
  have noted : unmentioned.Noted := Late.Noted.forgotten (m := m) (.after .empty _) forgotten
  have enough : unmentioned.toMachine.Suffices (takenBack unmentioned.notes) (· < 1)
      (fun j v => j = 1 ∧ v = 0) (fun _ => 1) (fun _ => none) fun _ => false := by
    refine ⟨⟨fun j le => ?_, fun j e at_j v ⟨one, _⟩ => ?_⟩, fun _ _ h => h.2 ▸ Nat.zero_lt_one,
      fun _ _ h => Nat.le_of_eq h.1.symm, fun _ _ h => h.2 ▸ rfl,
      fun _ _ _ _ _ _ _ no => (nomatch no), fun _ j _ _ _ belongs _ _ le => ?_⟩
    · match j, le with
      | 0, _ => exact ⟨fun r mem => r.fixed_within _ _ (fixed r mem), nofun,
          fun _ _ ⟨no, _⟩ => nomatch no⟩
      | 1, _ => exact ⟨List.forall_mem_singleton.2 (.var ⟨rfl, rfl⟩), nofun,
          fun v r ⟨_, zero⟩ _ found => by subst zero; cases found⟩
    · subst one; cases at_j
    · match j, le, belongs with
      | _ + 1, _, belongs => exact nomatch belongs.which
  obtain ⟨collected, noted'⟩ := noted.compact (next := 1) enough
    (⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, monotone_id, Nat.le_refl 1⟩ : Places (· < 1) id id id 1 1)
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, .forget spares forgotten (.collect collected noted'
    (Late.Run.of_run m' [.retry, .look 0] []))⟩

end Mettapedia.Machines.AssignableArguments.Controls
