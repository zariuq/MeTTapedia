module

public import Mettapedia.Machines.AssignableArguments.WaitingGoals
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls

/-!
# Controls: when a waiting goal may go

A goal is made by `freeze/2` in the programs below, and it stands in a register. SWI-Prolog wakes
the same goals, in the last program if a collection comes directly before the link.

* `go_together`: two goals wait for each other's variables, and nobody else has these. Both go, and
  the variables with them. One of them may not go alone, as long as the other counts like any
  register (`one_stays`).
* `goal_stays_iff`: the computation has bound `X`, and its goal has run. The goal of the alternative
  still waits. It may go exactly when the alternative does not have `X`, and the computation has no
  term with `X` in it either. For it could link this term, and the alternative would find `X` free
  there (`linked_wakes`).
* `asked_for`: a program that looks at a goal without waking it sees whether the goal has gone.
* `cut_wakes`: a program cuts an alternative before it links a term, and wakes a goal that it could
  not wake by going back step by step. So the rule asks for what a reader can get at, and not only
  for what a program can have in this way (`Layered.Has`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

/-- No goal waits. -/
def nobody : ℕ → ℕ → Prop := fun _ _ => False

/-- The goal in the register `x` waits for the variable `v`. -/
def waitsFor (x v : ℕ) : ℕ → ℕ → Prop := fun y w => y = x ∧ w = v

theorem no_goal {y : ℕ} : ¬ ∃ w, nobody y w := fun ⟨_, no⟩ => no

theorem other_register {x y v : ℕ} (ne : y ≠ x) : ¬ ∃ w, waitsFor x v y w := fun ⟨_, eq, _⟩ => ne eq

theorem has_been_woken {x v : ℕ} : ¬ ∃ w, waitsFor x v x w ∧ ¬ waitsFor x v x v :=
  fun ⟨_, _, no⟩ => no ⟨rfl, rfl⟩

/-! ## Goals that go together -/

/-- `freeze(X,g(Y)), freeze(Y,h(X)), …`. The variables 0 and 1 are `X` and `Y`, and the first two
registers hold them. Register 2 holds the goal that waits for `X`, and register 3 the one that waits
for `Y`. -/
def frozenBoth : List (Op String) :=
  [.fresh, .fresh, .build false "g" [some 1], .build false "h" [some 0]]

/-- The rest of the program comes back to `X` and the first goal only when `X` has been bound, and to
`Y` and the second goal only when `Y` has been bound. -/
def bothWait : Waiting := (fun x v => x < 4 ∧ v = x % 2, [])

/-- The machine after the two calls, when all four registers have been cleared. -/
def bothCleared : Late String :=
  {Late.after {rule := swi} frozenBoth with regs := [nothing, nothing, nothing, nothing]}

theorem bothCleared_unread (v : ℕ) : ¬ Reads bothCleared.toState (.var v) := by
  have fixed : ∀ r ∈ bothCleared.regs, r.fixed = true := List.forall_mem_cons.2 ⟨rfl,
    List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩⟩
  rintro (⟨r, mem, reaches⟩ | ⟨_, _, found, _⟩)
  · exact reaches.not_fixed (fixed r mem)
  · cases found

theorem bothCleared_forgotten :
    Forgotten bothWait.gone (Late.after {rule := swi} frozenBoth).toState bothCleared.toState :=
  have gone {x : ℕ} (lt : x < 4) : bothWait.gone.1 x := ⟨_, lt, rfl⟩
  .intro (live' := []) ⟨rfl, fun
    | 0 | 1 | 2 | 3 => .inr ⟨gone (by decide), fun _ eq => Option.some.inj eq ▸ rfl⟩
    | _ + 4 => .inl rfl⟩ .nil

/-- **Two goals that wait for each other's variables go together**, when nobody else has these. All
four registers are cleared, and the collection after this leaves no variable. -/
theorem go_together (rest : List (Op String))
    (awaits : (Late.after {rule := swi} frozenBoth).layered.Awaits bothWait rest) :
    ∃ n : Late String, Late.Run {rule := swi} (frozenBoth ++ rest) [.ok, .ok, .ok, .ok] n rest ∧
      n.next = 0 := by
  have noted : (Late.after {rule := swi} frozenBoth).Noted := .after .empty frozenBoth
  have allocated := (forgotten_ready noted (Late.allocated_after swi frozenBoth)
    bothCleared_forgotten).2
  have none (v : ℕ) (read : Reads bothCleared.toState (.var v)) : v < bothCleared.next :=
    (bothCleared_unread v read).elim
  have move := State.dense_jointMove (c := bothCleared.toState) rfl none
  have apart : ∀ j x v, bothWait.Waits j x v →
      v < (bothCleared.layered.reader j).next ∧ ¬ bothCleared.layered.InReach j v := by
    rintro (_ | _) x v ⟨waits, at_j, waited⟩
    · cases at_j
      exact ⟨show v < 2 from waited.2.trans_lt (Nat.mod_lt x Nat.zero_lt_two),
        fun got => bothCleared_unread v (reads_of_idle rfl got)⟩
    · cases at_j
  have first : Late.Run {rule := swi} (frozenBoth ++ rest) [.ok, .ok, .ok, .ok]
      (Late.after {rule := swi} frozenBoth) rest := .of_run _ frozenBoth rest
  have collected : Late.Run bothCleared rest [] bothCleared.dense rest :=
    .collect (JointMove.collected (m' := bothCleared.dense) move (Nat.zero_le _) rfl)
      (.of_idle move.live' rfl rfl (Nat.zero_le _)) .done
  refine ⟨bothCleared.dense,
    first.trans (.forget_goals noted bothCleared_forgotten allocated apart awaits collected), ?_⟩
  exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v mem =>
    bothCleared_unread v ((State.mem_reached none).1 mem))

/-- **One of them may not go alone.** The other counts like any register then, and its term has `X`.
The program looks into `h(X)`, binds `X`, and comes back to `g(Y)`. -/
theorem one_stays :
    let m : Late String := {Late.after {rule := swi} frozenBoth with
      regs := [nothing, nothing, .shared "g" [.var 1], .shared "h" [.var 0]]}
    let rest := [.arg 3 0, const "a", .bind 4 5, .look 2]
    m.layered.Awaits (waitsFor 2 0, []) rest ∧ (m.outs rest).getLast? = some (.term "g" 1) ∧
    ({m with regs := [nothing, nothing, nothing, .shared "h" [.var 0]]}.outs rest).getLast? =
      some (.term "0" 0) :=
  ⟨⟨List.forall_mem_singleton.2 (other_register (by decide)), nofun,
    List.forall_mem_cons.2 ⟨other_register (by decide),
      List.forall_mem_singleton.2 (other_register (by decide))⟩,
    List.forall_mem_singleton.2 has_been_woken, trivial⟩, rfl, rfl⟩

/-! ## The goal of an alternative -/

/-- `freeze(X,g), T = f(X), ( X = a, …`. The variable 0 is `X`. Register 1 holds `T`, and register 2
the goal. -/
def boundThen : List (Op String) :=
  [.fresh, .build false "f" [some 0], const "g", .save, const "a", .bind 0 3]

/-- The machine then. The goal of the computation has run. The computation has `T` left if `term` is
true, and the alternative has `X` left if `name` is. When `goal` is false, the goal of the alternative
has gone. -/
def frozen (goal term name : Bool) : Late String :=
  {Late.after {rule := swi} boundThen with
    regs := [nothing, if term then .shared "f" [.var 0] else nothing, nothing, .located "a" []]
    live := [⟨0, [if name then .var 0 else nothing, nothing,
      if goal then .located "g" [] else nothing]⟩]}

/-- The goal of the alternative waits for `X`. -/
def asleep : Waiting := (nobody, [waitsFor 2 0])

theorem frozen_ready (goal term name : Bool) :
    (frozen goal term name).Noted ∧ (frozen goal term name).layered.Allocated := by
  have fixed {r : Ref String} {s : Option (Ref String)} (fixed : r.fixed = true) :
      some r = s ∨ True ∧ ∀ t, some r = some t → t.fixed = true :=
    .inr ⟨trivial, fun _ eq => Option.some.inj eq ▸ fixed⟩
  have either (b : Bool) (r : Ref String) : some (if b then r else nothing) = some r ∨
      True ∧ ∀ t, some (if b then r else nothing) = some t → t.fixed = true := by
    cases b
    · exact fixed rfl
    · exact .inl rfl
  exact forgotten_ready (gone := (fun _ => True, [fun _ => True]))
    (c := (frozen goal term name).toState) (.after .empty boundThen)
    (Late.allocated_after swi boundThen) (.intro ⟨rfl, fun
      | 0 | 2 => fixed rfl
      | 1 => either term _
      | _ + 3 => .inl rfl⟩ (.cons ⟨rfl, fun
      | 0 => either name _
      | 1 => fixed rfl
      | 2 => either goal _
      | _ + 3 => .inl rfl⟩ .nil))

/-- **When the goal of the alternative may go.** It may go exactly when the computation has no `T`, and
the alternative has no `X`. The computation has bound `X`, but that does not matter: the retry sets
`X` free. -/
theorem goal_stays_iff (term name : Bool) :
    (∀ ops, (frozen true term name).layered.Awaits asleep ops → Spares asleep.gone ops) ↔
      term = false ∧ name = false := by
  obtain ⟨noted, allocated⟩ := frozen_ready false term name
  have without : (frozen true term name).layered.Forgotten asleep.gone
      (frozen false term name).layered :=
    (frozen_ready true term name).1.layered_forgotten (c' := (frozen false term name).toState)
      (.intro ⟨rfl, fun _ => .inl rfl⟩ (.cons ⟨rfl, fun
        | 0 | 1 | _ + 3 => .inl rfl
        | 2 => .inr ⟨⟨0, rfl, rfl⟩, fun _ eq => Option.some.inj eq ▸ rfl⟩⟩ .nil))
  have only {j x v : ℕ} (waited : asleep.Waits j x v) : j = 1 ∧ x = 2 ∧ v = 0 := by
    obtain ⟨waits, at_j, waited⟩ := waited
    match j with
    | 0 => cases at_j; exact waited.elim
    | 1 => cases at_j; exact ⟨rfl, waited⟩
    | _ + 2 => cases at_j
  have values : (frozen false term name).layered.Values := by
    refine ⟨fun j inside => ?_, fun j v r got found => ?_⟩
    · match j, inside with
      | 0, _ => exact List.forall_mem_cons.2 ⟨.shared, List.forall_mem_cons.2
          ⟨by cases term <;> exact .shared, List.forall_mem_cons.2 ⟨.shared,
            List.forall_mem_singleton.2 .located⟩⟩⟩
      | 1, _ => exact List.forall_mem_cons.2 ⟨by cases name; exacts [.shared, .free rfl],
          List.forall_mem_cons.2 ⟨.shared, List.forall_mem_singleton.2 .shared⟩⟩
    · match j, got.inside, allocated j v got, found with
      | 0, _, lt, found =>
        obtain rfl := Nat.lt_one_iff.1 lt
        cases found
        exact .located
      | 1, _, lt, found =>
        obtain rfl := Nat.lt_one_iff.1 lt
        cases found
  have waits : asleep.Waits 1 2 0 := ⟨_, rfl, rfl, rfl⟩
  refine (noted.goals_may_go_iff allocated values without ⟨rfl, fun j now at_j x gone => ?_⟩
    fun j x v waited => ?_).trans ⟨fun apart => ⟨?_, ?_⟩, ?_⟩
  · match j with
    | 0 => cases at_j; exact (no_goal gone).elim
    | 1 =>
      cases at_j
      obtain ⟨_, rfl, _⟩ := gone
      exact ⟨nothing, rfl, rfl⟩
    | _ + 2 => cases at_j
  · obtain ⟨rfl, _, rfl⟩ := only waited
    exact ⟨Nat.zero_lt_one, rfl⟩
  · cases term
    · rfl
    · exact (apart 1 2 0 waits (.linked (j := 0) (.reads (Nat.zero_le _)
        (.inl ⟨_, .tail _ (.head _), .part (.head _) .here⟩)) rfl Nat.zero_lt_one .here)).elim
  · cases name
    · rfl
    · exact (apart 1 2 0 waits (.reads (Nat.le_refl 1) (.inl ⟨_, .head _, .here⟩))).elim
  · rintro ⟨rfl, rfl⟩ j x v waited got
    clear waited
    have fixed : ∀ j ≤ 1, ∀ r ∈ ((frozen false false false).layered.reader j).regs, r.fixed = true :=
      fun
      | 0, _ => List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2
          ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩⟩
      | 1, _ => List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl,
          List.forall_mem_singleton.2 rfl⟩⟩
    induction got with
    | @reads j v inside read =>
      rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, _⟩
      · exact reaches.not_fixed (fixed j inside r mem)
      · exact nomatch (congrFun (View.reader_kept ..) k).symm.trans found
    | linked _ _ _ _ ih => exact ih

/-- **The computation can wake the goal of the alternative**, though the alternative has no `X`: in
`freeze(X,g), T = f(X), ( X = a, nb_linkval(k,T), fail ; nb_getval(k,K), arg(1,K,Y), Y = b )` the
goal runs a second time. The program here looks at it then, and sees whether it is still there. -/
theorem linked_wakes :
    let rest := [.put 0 1, .retry, .get 0, .arg 3 0, const "b", .bind 4 5, .look 2]
    (frozen true true false).layered.Awaits asleep rest ∧
    ((frozen true true false).outs rest).getLast? = some (.term "g" 0) ∧
    ((frozen false true false).outs rest).getLast? = some (.term "0" 0) :=
  ⟨⟨fun _ _ => no_goal, nofun, nofun, List.forall_mem_singleton.2 (other_register (by decide)), nofun,
    List.forall_mem_cons.2 ⟨other_register (by decide),
      List.forall_mem_singleton.2 (other_register (by decide))⟩,
    List.forall_mem_singleton.2 has_been_woken, trivial⟩, rfl, rfl⟩

/-- **A program that looks at a goal without waking it** sees whether the goal has gone, though it
could never have been woken. -/
theorem asked_for :
    let rest := [.retry, .look 2]
    ((frozen true false false).outs rest).getLast? = some (.term "g" 0) ∧
    ((frozen false false false).outs rest).getLast? = some (.term "0" 0) ∧
    ¬ (frozen true false false).layered.Awaits asleep rest :=
  ⟨rfl, rfl, fun ⟨_, used, _⟩ => used 2 (.head _) ⟨0, rfl, rfl⟩⟩

/-! ## An alternative is cut before the link -/

/-- `freeze(X,g), ( S = f(Y), ( Y = X, X = a, …`. The variables 0 and 1 are `X` and `Y`. Register 1
holds the goal, and register 3 holds `S`. -/
def boundInner : List (Op String) :=
  [.fresh, const "g", .save, .build false "f" [none], .save, .bind 2 0, const "a", .bind 0 4]

/-- The machine then. The computation has `S` left, and the outer alternative its goal, if `goal` is
true. -/
def cutting (goal : Bool) : Late String :=
  {Late.after {rule := swi} boundInner with
    regs := [nothing, nothing, nothing, .shared "f" [.var 1], nothing]
    live := [⟨0, [nothing, nothing, nothing, nothing]⟩,
      ⟨0, [nothing, if goal then .located "g" [] else nothing]⟩]}

/-- What a program can have. In particular it never has `X`. -/
theorem had_in_cutting {i j : ℕ} {t : Ref String} (has : (cutting false).layered.Has i j t) :
    t = nothing ∨ t = .shared "f" [.var 1] ∨ t = .var 1 ∨ t = .located "a" [] := by
  have empty {σ : ℕ → Option (Ref String)} {t : Ref String} (path : Reaches σ nothing t) :
      t = nothing := by
    cases path with
    | here => rfl
    | part mem => cases mem
  have term {σ : ℕ → Option (Ref String)} {t : Ref String}
      (path : Reaches σ (.shared "f" [.var 1]) t) :
      t = .shared "f" [.var 1] ∨ Reaches σ (.var 1) t := by
    cases path with
    | here => exact .inl rfl
    | part mem path =>
      cases List.mem_singleton.1 mem
      exact .inr path
  induction has with
  | @reads t inside read whole =>
    rcases read with ⟨r, mem, path⟩ | ⟨k, r, found, _⟩
    · match i, inside, mem, path, whole with
      | 0, _, mem, path, whole =>
        have : r = nothing ∨ r = .shared "f" [.var 1] := (List.forall_mem_cons.2 ⟨.inl rfl,
          List.forall_mem_cons.2 ⟨.inl rfl, List.forall_mem_cons.2 ⟨.inl rfl,
            List.forall_mem_cons.2 ⟨.inr rfl, List.forall_mem_singleton.2 (.inl rfl)⟩⟩⟩⟩ :
          ∀ r ∈ [nothing, nothing, nothing, .shared "f" [.var 1], nothing],
            r = nothing ∨ r = .shared "f" [.var 1]) r mem
        rcases this with rfl | rfl
        · exact .inl (empty path)
        rcases term path with eq | path
        · exact .inr (.inl eq)
        -- Here `Y` refers to `X`, and `X` holds the `a`.
        cases path with
        | here => exact .inr (.inr (.inl rfl))
        | bound found path =>
          cases (show some (Ref.var 0) = some _ from found)
          cases path with
          | here => cases whole with | free no => exact nomatch (show some _ = none from no)
          | bound found path =>
            cases (show some (Ref.located "a" []) = some _ from found)
            cases path with
            | here => exact .inr (.inr (.inr rfl))
            | cell mem => cases mem
      | 1, _, mem, path, _ =>
        obtain rfl := (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl,
          List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩⟩ :
          ∀ r ∈ [nothing, nothing, nothing, nothing], r = nothing) r mem
        exact .inl (empty path)
      | 2, _, mem, path, _ =>
        obtain rfl := (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩ :
          ∀ r ∈ [nothing, nothing], r = nothing) r mem
        exact .inl (empty path)
    · exact nomatch (congrFun (View.reader_kept ..) k).symm.trans found
  | @linked j k s t _ lt inside path _ ih =>
    -- Both alternatives find `Y` free.
    have free : ((cutting false).layered.reader k).store 1 = none := match k, lt, inside with
      | 1, _, _ | 2, _, _ => rfl
    have stays {t : Ref String} (path : Reaches ((cutting false).layered.reader k).store (.var 1) t) :
        t = .var 1 := by
      cases path with
      | here => rfl
      | bound found => exact nomatch free.symm.trans found
    rcases ih with rfl | rfl | rfl | rfl
    · exact .inl (empty path)
    · exact .inr ((term path).imp_right fun path => .inl (stays path))
    · exact .inr (.inr (.inl (stays path)))
    · cases path with
      | here => exact .inr (.inr (.inr rfl))
      | cell mem => cases mem

/-- **A cut before the link wakes more.** In `freeze(X,g), ( S = f(Y), once((Y = X, X = a ; true)),
nb_linkval(k,S), fail ; nb_getval(k,K), arg(1,K,Z), Z = b )` the outer alternative knows `X`, and the
retry sets it free. It did not know `Y`, so `Y` still refers to `X`. Thus `Z` is `X`, and the goal
runs. After a retry of the inner alternative `Y` would be free, and no program that goes back step by
step has `X`. But the outer alternative can get at `X` in the sense of the rule. -/
theorem cut_wakes :
    let waiting : Waiting := (nobody, [nobody, waitsFor 1 0])
    let rest := [.cut 1, .put 0 3, .retry, .get 0, .arg 2 0, const "b", .bind 3 4, .look 1]
    ((cutting true).layered.Awaits waiting rest ∧
      ((cutting true).outs rest).getLast? = some (.term "g" 0) ∧
      ((cutting false).outs rest).getLast? = some (.term "0" 0)) ∧
    (cutting false).layered.InReach 2 0 ∧ ∀ i, ¬ (cutting false).layered.Has i 2 (.var 0) := by
  refine ⟨⟨⟨nofun, fun _ _ => no_goal, nofun, nofun,
    List.forall_mem_singleton.2 (other_register (by decide)), nofun,
    List.forall_mem_cons.2 ⟨other_register (by decide),
      List.forall_mem_singleton.2 (other_register (by decide))⟩,
    List.forall_mem_singleton.2 has_been_woken, trivial⟩, rfl, rfl⟩, ?_, fun i has => ?_⟩
  · exact .linked (j := 1) (.linked (j := 0) (.reads (Nat.zero_le _) (.inl ⟨_,
      .tail _ (.tail _ (.tail _ (.head _))), .part (.head _) (.bound rfl .here)⟩)) rfl Nat.zero_lt_two
      .here) rfl Nat.zero_lt_one .here
  · rcases had_in_cutting has with no | no | no | no <;> cases no

end Mettapedia.Machines.AssignableArguments.Controls
