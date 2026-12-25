module

public import Mettapedia.Machines.AssignableArguments.MarksOnCycles
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls

/-!
# Controls: where a cycle has to be marked

* A content that mentions its own variable needs a mark (`loop_needs_mark`).
* **A retry can close a cycle** (`retry_closes_cycle`). When the last content of the cycle is written,
  nothing leads back in the store. The cycle comes about when the retry brings an older content back.
  So the first rule is not enough for a write for good. In Prolog this is
  `T = f(g(V)), ( setarg(1,T,b), nb_setarg(1,T,V), fail ; true )` (`cyclic_after_retry`).
* **What counts is what this retry brings back** (`plain_rule_fails`). A machine that leaves some
  records alone finds other contents than a plain log would give it. By the rule for the plain log no
  store of these programs needs a mark, and after the retry a walk goes round for ever. The rule of
  the machine asks for a mark at each of the stores (`stores_need_marks`), and with such marks the
  walks end (`walks_end_with_marks`). So they do when the retry uses its freedom
  (`free_retry_with_marks`), and after a collection (`collected_with_marks`).
* A variable that the alternative finds free does not count (`free_needs_no_mark`), and if no
  alternative is open, only what leads back needs a mark (`without_alternatives`). The rule for writes
  for good asks for more marks than are needed (`rule_not_exact`, `one_mark_is_enough`).
* The same term with another mark is another content (`same_term_other_mark`). And a mark has to come
  back with its content (`mark_comes_back`, `machine_brings_mark_back`).
* A walk can meet as many variables as `walk_length_le` allows (`longest_walk`).
* What a reader knows may mention only what it knows (`closed_needed`), and the readers have to stand
  in a row (`row_needed`).
* A machine that leaves out the records of variables that no alternative knows has to drop such
  records at a cut as well. Otherwise a retry can close a cycle without a mark, though each write
  followed the first rule (`untidy_cut_closes_cycle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MarkedCycles.Controls

open Relation (TransGen ReflTransGen)
open ObservedUndoLog (replace)
open AssignableArguments (Ref Op Out Reaches Choice Machine Late Leaves after outs mapped written
  mapped_marked leaves_marking marking_written marked_run marked_run_walks_end)
open AssignableArguments.Controls (const)

/-! ## Contents that list what they mention -/

/-- Contents that list the variables that they mention. The second part says whether there is a
mark. -/
def listed : Marking ℕ (List ℕ × Bool) := ⟨fun c v => v ∈ c.1, fun c => c.2 = true⟩

/-- **A content that mentions its own variable needs a mark**: `X = f(X)`. -/
theorem loop_needs_mark (mark : Bool) :
    listed.CyclesMarked (Function.update (fun _ => none) 0 (some ([0], mark))) ↔ mark = true := by
  refine cyclesMarked_iff_leadsBack.trans ⟨fun rule => rule 0 trivial _ (Function.update_self ..)
    ⟨0, .head _, .refl⟩, ?_⟩
  rintro marked v _ c found _
  by_cases here : v = 0
  · subst here
    rw [Function.update_self] at found
    cases found
    exact marked
  · rw [Function.update_of_ne here] at found
    cases found

/-- **What a newer reader knows can be handed to an older one only if they stand in a row.** The first
reader knows the variable 0 and finds nothing in it. The second knows no variable, and in this one it
finds a content that mentions it. -/
theorem row_needed :
    let R : Readers ℕ (List ℕ × Bool) :=
      ⟨1, fun j v => j = 0 ∧ v = 0, fun j _ => if j = 0 then none else some ([0], false)⟩
    listed.Safe R ∧ R.Known 1 0 ∧ ¬ listed.CyclesMarked (R.finds 1) (R.Known 1) := by
  intro R
  refine ⟨?_, ⟨0, Nat.zero_le _, rfl, rfl⟩, fun cycles => cycles 0 ⟨0, Nat.zero_le _, rfl, rfl⟩
    (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩)⟩
  rintro j _ v ⟨rfl, _⟩ cycle
  obtain ⟨_, ⟨_, found, _⟩, _⟩ := TransGen.head'_iff.1 cycle
  cases found

/-- `T = f(g(V))`, and an alternative is saved. The variable 0 is the argument of `f`, and 1 is `V`. -/
def saved : Heap ℕ (List ℕ × Bool) := ⟨Function.update (fun _ => none) 0 (some ([1], false)), []⟩

/-- Then `setarg(1,T,b)`. -/
def assigned : Heap ℕ (List ℕ × Bool) := saved.write 0 (some ([], false))

/-- Then `nb_setarg(1,T,V)`: from now on `V` refers to the argument of `f`. -/
def referred (mark : Bool) : Heap ℕ (List ℕ × Bool) := replace assigned 1 (some ([0], mark))

theorem saved_mentions {v w : ℕ} {c : List ℕ × Bool} (found : saved.store v = some c)
    (mentions : w ∈ c.1) : v = 0 ∧ w = 1 := by
  have found : (Function.update (fun _ => none) 0 (some ([1], false)) :
    ℕ → Option (List ℕ × Bool)) v = some c := found
  by_cases here : v = 0
  · subst here
    rw [Function.update_self] at found
    cases found
    exact ⟨rfl, List.mem_singleton.1 mentions⟩
  · rw [Function.update_of_ne here] at found
    cases found

theorem assigned_mentions {v w : ℕ} {c : List ℕ × Bool} (found : assigned.store v = some c) :
    w ∉ c.1 := by
  have found : Function.update saved.store 0 (some ([], false)) v = some c := found
  by_cases here : v = 0
  · subst here
    rw [Function.update_self] at found
    cases found
    exact List.not_mem_nil
  · rw [Function.update_of_ne here] at found
    exact fun mentions => here (saved_mentions found mentions).1

theorem safe_saved : listed.SafeLog saved [0] :=
  Marking.SafeLog.empty.run (M := listed) (q := (saved, [0])) (.tail (.single (.new 0
    (some ([1], false)) nofun nofun fun c eq => by
      cases eq; exact fun mem => nomatch List.mem_singleton.1 mem)) .save)

theorem safe_assigned : listed.SafeLog assigned [0] :=
  (Marking.Step.write 0 (some ([], false)) fun c eq need => by
    cases eq
    rcases need with ⟨_, mentions, _⟩ | ⟨lasting, _⟩
    · cases mentions
    · exact lasting.elim).safe safe_saved

/-- **A retry can close a cycle.** `nb_setarg(1,T,V)` writes a content that leads back to `V` neither
in the store nor through a new variable, so the first rule asks for no mark. But the alternative finds
`g(V)` in the argument of `f`, and there the way back is. Without a mark the cycle that the retry
closes has none, and a walk over it never ends. With a mark all is well. -/
theorem retry_closes_cycle :
    ¬ listed.LeadsBack assigned.store 1 ([0], false) ∧
    (atRetry assigned 0 0 = some ([1], false) ∧ assigned.store 0 = some ([], false)) ∧
    (∀ mark, listed.SafeLog (referred mark) [0] ↔ mark = true) ∧
    ∀ met, ¬ Acc (fun q p => listed.Walk (atRetry (referred false) 0) p q) (met, 0) := by
  refine ⟨not_leadsBack_of_unmentioned (fun mem => nomatch List.mem_singleton.1 mem)
    fun _ _ found => assigned_mentions found, ⟨rfl, rfl⟩, fun mark => ⟨fun after => ?_, ?_⟩,
    never_ends (.head ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩
      (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩))⟩
  · exact cyclesMarked_iff_leadsBack.1 (after.safe 1 (Nat.le_refl 1)) 1 trivial ([0], mark) rfl
      ⟨0, .head _, .single ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩⟩
  · rintro rfl
    exact (Marking.Step.lasting 1 _ fun c eq _ => by cases eq; rfl).safe safe_assigned

/-- **A variable that was only free does not count.** `T = f(g(V)), ( V = a, nb_setval(k,h(T)), … ; … )`
binds `V`, and the alternative finds it free. What is stored for good then needs no mark. -/
theorem free_needs_no_mark :
    let bound := saved.write 1 (some ([], false))
    atRetry bound 0 1 = none ∧ bound.store 1 = some ([], false) ∧
    listed.Step (bound, [0]) (replace bound 2 (some ([0], false)), [0]) := by
  intro bound
  refine ⟨rfl, rfl, .lasting 2 _ fun c eq need => ?_⟩
  cases eq
  rcases need with back | ⟨_, _, j, inside, v, _, _, c', found, other⟩
  · refine absurd back (not_leadsBack_of_unmentioned (fun mem => nomatch List.mem_singleton.1 mem)
      fun v c found mentions => ?_)
    have found : Function.update saved.store 1 (some ([], false)) v = some c := found
    by_cases here : v = 1
    · subst here
      rw [Function.update_self] at found
      cases found
      cases mentions
    · rw [Function.update_of_ne here] at found
      exact absurd (saved_mentions found mentions).2 (by decide)
  · refine (other (present_of_free_records (List.forall_mem_singleton.2 ?_) inside found)).elim
    exact List.forall_mem_singleton.2 rfl

/-- **The rule for writes for good asks for more marks than are needed.** The alternative finds
another content in the argument of `f`. But what is stored now leads back to its variable in neither
store. -/
theorem rule_not_exact :
    listed.Needs (.ofLog assigned [0]) 2 True ([0], false) ∧
    listed.SafeLog (replace assigned 2 (some ([0], false))) [0] := by
  refine ⟨.inr ⟨trivial, ⟨0, .head _⟩, 1, Nat.le_refl 1, 0, trivial, by decide, ([1], false), rfl,
    by decide⟩, safe_assigned.order, ((Marking.Written.replace listed assigned [0] 2 _).safe_iff
      (.ofLog ..) safe_assigned.safe).2 fun j inside _ _ c eq => ?_⟩
  cases eq
  refine fun back => absurd back (not_leadsBack_of_unmentioned
    (fun mem => nomatch List.mem_singleton.1 mem) fun v c found mentions => ?_)
  match j, inside with
  | 0, _ => exact assigned_mentions found mentions
  | 1, _ =>
    have found : saved.store v = some c :=
      (congrFun ((atRetry_write (L := saved) (Nat.zero_le _)).trans atRetry_length) v).symm.trans found
    exact absurd (saved_mentions found mentions).2 (by decide)

/-- `T = t(_), W = w(_), ( nb_linkarg(1,T,W), setarg(1,T,0), nb_linkarg(1,T,W), …`. The variable 0 is
the argument of `T`, and 1 that of `W`. The last store has a mark, the first has none. -/
def again : Heap ℕ (List ℕ × Bool) :=
  let first : Heap ℕ (List ℕ × Bool) := ⟨Function.update (fun _ => none) 0 (some ([1], false)), []⟩
  replace (first.write 0 (some ([], false))) 0 (some ([1], true))

/-- **The same term with another mark is another content.** `… nb_linkarg(1,W,T), fail ; true )`. In the
store `T` leads to `W` through a mark, and the alternative finds the same term there, without one. So
what is stored now needs a mark. A machine that compares the terms alone sees no difference, and then
a walk goes round for ever. -/
theorem same_term_other_mark :
    (atRetry again 0 0 = some ([1], false) ∧ again.store 0 = some ([1], true)) ∧
    ¬ listed.LeadsBack again.store 1 ([0], false) ∧
    listed.Needs (.ofLog again [0]) 1 True ([0], false) ∧
    ∀ met, ¬ Acc (fun q p => listed.Walk (atRetry (replace again 1 (some ([0], false))) 0) p q)
      (met, 1) := by
  refine ⟨⟨rfl, rfl⟩, ?_, .inr ⟨trivial, ⟨0, .head _⟩, 1, Nat.le_refl 1, 0, trivial, by decide,
    ([1], false), rfl, by decide⟩, never_ends (.head ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩
      (.single ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩))⟩
  rintro ⟨u, mentions, path⟩
  obtain rfl := List.mem_singleton.1 mentions
  rcases path.cases_head with same | ⟨_, ⟨c, found, free, _⟩, _⟩
  · cases same
  · have found : (some ([1], true) : Option (List ℕ × Bool)) = some c := found
    cases found
    exact free rfl

/-- **A mark has to come back with its content.** `X = f(X)` is marked. Then `setarg(1,X,b)` needs no
mark. If the retry brought the content back, but left it the mark that the variable has now, then the
cycle would have none. -/
theorem mark_comes_back :
    let loop : Heap ℕ (List ℕ × Bool) := ⟨Function.update (fun _ => none) 0 (some ([0], true)), []⟩
    let L := loop.write 0 (some ([], false))
    let apart := fun v => (atRetry L 0 v).map fun c => (c.1, ((L.store v).map Prod.snd).getD false)
    listed.CyclesMarked (atRetry L 0) ∧ ¬ listed.CyclesMarked apart := by
  intro loop L apart
  refine ⟨?_, fun cycles => cycles 0 trivial
    (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩)⟩
  rw [show atRetry L 0 = atRetry loop 0 from atRetry_write (Nat.zero_le _),
    show atRetry loop 0 = loop.store from atRetry_length]
  exact (loop_needs_mark true).2 rfl

/-- **What a reader knows may mention only what it knows.** An alternative knows the variable 0 alone,
and finds there what it found before, when every cycle was marked: a content that mentions the
variable 1. This one holds now a content that mentions 0. So there is a cycle through a variable that
the alternative knows, and none of the two contents ever led back when it was written. -/
theorem closed_needed :
    let both := Function.update saved.store 1 (some ([0], false))
    listed.CyclesMarked saved.store ∧ (∀ v, v = 0 → both v = saved.store v) ∧
    ¬ listed.CyclesMarked both (· = 0) ∧ ¬ listed.Closed both (· = 0) := by
  intro both
  have here : both 0 = some ([1], false) := rfl
  refine ⟨safe_saved.safe 0 (Nat.zero_le _), fun v eq => ?_, fun cycles => cycles 0 rfl
    (.head ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩
      (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩)), fun closed =>
    absurd (closed 0 1 rfl ⟨_, here, .head _⟩) (by decide)⟩
  subst eq
  rfl

/-! ## In Prolog -/

/-- A term mentions the variables that occur in it. No term has a mark. -/
def unmarked : Marking ℕ (Ref String) := ⟨fun r v => Reaches (fun _ => none) r (.var v), fun _ => False⟩

/-- `T = f(g(V)), ( setarg(1,T,b), …`, where the argument of `f` becomes free for good. The variable 0
is `V`, and 1 is the argument of `f`. -/
def beforeStore : List (Op String) :=
  [.build true "g" [none], .build true "f" [some 1], .save, const "b", .assign true 2 0 (some 3),
    .assign false 2 0 none, .arg 2 0]

/-- `… nb_setarg(1,T,V), fail ; true )`. From the store on `V` refers to the argument. -/
def stored : List (Op String) := beforeStore ++ [.assign false 1 0 (some 4), .retry]

/-- **The same in Prolog.** At the store the argument of `f` is free, and `V` leads nowhere. The
alternative finds `g(V)` there. After the retry the argument of `g` is `g(…)` itself, and no term on
the cycle has a mark. -/
theorem cyclic_after_retry :
    let before := (after {} beforeStore).heap
    ¬ unmarked.LeadsBack before.store 0 (.var 1) ∧
    (atRetry before 0 1 = some (.located "g" [0]) ∧ before.store 1 = none) ∧
    outs (after {} stored) [.arg 2 0, .arg 3 0, .look 4, .same 3 4] = [.ok, .ok, .term "g" 1, .ok] ∧
    ¬ unmarked.CyclesMarked (after {} stored).heap.store := by
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, fun cycles => cycles 0 trivial
    (.head ⟨.var 1, rfl, not_false, .here⟩ (.single ⟨.located "g" [0], rfl, not_false,
      .cell (.head _) .here⟩))⟩
  rintro ⟨u, mentions, path⟩
  cases mentions with
  | bound found => cases found
  | here =>
    rcases path.cases_head with same | ⟨_, ⟨c, found, _⟩, _⟩
    · cases same
    · have found : (none : Option (Ref String)) = some c := found
      cases found

/-- `T = t(_), ( W = w(_), X = x(W), once(setarg(1,X,k)), setarg(1,W,X), nb_setarg(1,T,X), fail ;
true )`. The arguments of `t`, `w` and `x` are the variables 0, 1 and 2. -/
def linkedAfterCut : List (Op String) :=
  [.build true "t" [none], .save, .build true "w" [none], .build true "x" [some 3], .save, const "k",
    .assign true 4 0 (some 5), .cut 1, .assign true 3 0 (some 4), .assign false 1 0 (some 4), .retry]

/-- **Records that are left out must also be dropped.** No alternative knows `W` when it is assigned,
and the change has no record. `X` was known to the alternative that is cut before. If its record is
still there, the retry brings `W` back into `X`, and `X` is still in `W`. Each write followed the
first rule, and a mark on what is stored for good, in `T`, is not on this cycle. In this program there
is no cycle in a machine that keeps all records, which ends with `t(x(w(_)))`, and none in a machine
that drops those that serve no alternative, which ends with `t(x(k))`. -/
theorem untidy_cut_closes_cycle :
    ((Machine.after {} linkedAfterCut).heap.store 1 = some (.located "x" [2]) ∧
      (Machine.after {} linkedAfterCut).heap.store 2 = some (.located "w" [1])) ∧
    ¬ unmarked.CyclesMarked (Machine.after {} linkedAfterCut).heap.store ∧
    ((after {} linkedAfterCut).heap.store 1 = none ∧
      (after {} linkedAfterCut).heap.store 2 = some (.located "w" [1])) ∧
    ((Late.after {} linkedAfterCut).heap.store 1 = some (.located "x" [2]) ∧
      (Late.after {} linkedAfterCut).heap.store 2 = some (.located "k" [])) ∧
    let ask : List (Op String) := [.arg 1 0, .arg 2 0, .look 3]
    outs (after {} linkedAfterCut) ask = [.ok, .ok, .term "w" 1] ∧
    Late.outs {} (linkedAfterCut ++ ask) = List.replicate 13 .ok ++ [.term "k" 0] :=
  ⟨⟨rfl, rfl⟩, fun cycles => cycles 1 trivial
    (.head ⟨.located "x" [2], rfl, not_false, .cell (.head _) .here⟩
      (.single ⟨.located "w" [1], rfl, not_false, .cell (.head _) .here⟩)),
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## A retry that leaves some records alone -/

/-- `( T = t(_), W = w(_), X = x(_), setarg(1,T,W), nb_linkval(k,T), setarg(1,T,0), …`. The arguments
of `t`, `w` and `x` are the variables 0, 1 and 2. The alternative does not know `T` when `W` is put
into it, and knows it at the next assignment. So its retry leaves the first record alone and takes the
second back, and it finds `W` in `T`. In a plain log it would find the argument free. -/
def linked : List (Op String) :=
  [.save, .build true "t" [none], .build true "w" [none], .build true "x" [none],
    .assign true 1 0 (some 3), .put 1 1, const "0", .assign true 1 0 (some 6)]

/-- `nb_linkarg(1,W,T)`. -/
def wToT : Op String := .assign false 3 0 (some 1)

/-- `nb_linkarg(1,W,X)`. -/
def wToX : Op String := .assign false 3 0 (some 5)

/-- `nb_linkarg(1,X,T)`. -/
def xToT : Op String := .assign false 5 0 (some 1)

/-- The heap after a program in which nothing gets a mark. -/
def bare (ops : List (Op String)) : Heap ℕ (Ref String × Bool) :=
  mapped (fun r => (r, false)) (Late.after {} ops).heap

/-- A located term mentions its locations alone. -/
theorem mem_of_mentions {f : String} {us : List ℕ} {w : ℕ}
    (mentions : Reaches (fun _ => none) (.located f us) (.var w)) : w ∈ us :=
  (Ref.Within.located (reads := (· ∈ us)) (assigns := fun _ => True) fun _ mem =>
    ⟨mem, trivial⟩).mentions mentions

/-- When contents mention only variables of a lower rank, there is no cycle. -/
theorem cyclesMarked_of_rank {X C : Type*} {M : Marking X C} {σ : X → Option C} (rank : X → ℕ)
    (lower : ∀ v w, M.Blind σ v w → rank w < rank v) : M.CyclesMarked σ := fun v _ cycle => by
  have round := TransGen.lift (p := fun a b : ℕ => b < a) rank lower v v cycle
  rw [Relation.transGen_eq_self] at round
  exact Nat.lt_irrefl _ round

/-- **A walk can be as long as the bound.** In `X = f(Y), Y = g(X)` the content of `Y` has a mark. A
walk from `X` meets `X`, `Y`, and `X` and `Y` once more. With one content that has a mark and one that
has none, no walk meets more than these four. -/
theorem longest_walk :
    let σ : ℕ → Option (List ℕ × Bool) := fun v =>
      if v = 0 then some ([1], false) else if v = 1 then some ([0], true) else none
    (∃ walk, ((∅, 0) :: walk).IsChain (listed.Walk σ) ∧ walk.length + 1 = 4) ∧
      ∀ p walk, (p :: walk).IsChain (listed.Walk σ) → walk.length + 1 ≤ 4 := by
  intro σ
  have fromX (met : Finset ℕ) : listed.Walk σ (met, 0) (met, 1) :=
    .blind ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩ (Finset.Subset.refl _)
  refine ⟨⟨[(∅, 1), ({1}, 0), ({1}, 1)], List.isChain_cons_cons.2 ⟨fromX ∅, List.isChain_cons_cons.2
    ⟨.marked rfl rfl (Finset.notMem_empty 1) (.head _) (Finset.empty_subset _)
      (Finset.mem_singleton_self 1), List.isChain_cons_cons.2 ⟨fromX {1}, List.isChain_singleton _⟩⟩⟩,
    rfl⟩, fun p walk => walk_length_le (known := fun _ => True) (unmarked := {0}) (marks := {1})
      (fun _ _ _ _ => trivial) (cyclesMarked_of_rank (fun v => 1 - v) ?_) ?_ ?_ p trivial walk⟩
  · rintro v w ⟨c, found, free, mentions⟩
    rcases v with _ | _ | v
    · obtain rfl := Option.some.inj found
      obtain rfl := List.mem_singleton.1 mentions
      exact Nat.zero_lt_one
    · obtain rfl := Option.some.inj found
      exact (free rfl).elim
    · exact nomatch (found : none = some c)
  · rintro (_ | _ | v) _ c found free
    · exact Finset.mem_singleton_self 0
    · obtain rfl := Option.some.inj found
      exact (free rfl).elim
    · exact nomatch (found : none = some c)
  · rintro (_ | _ | v) _ c found mark
    · obtain rfl := Option.some.inj found
      exact (Bool.false_ne_true mark).elim
    · exact Finset.mem_singleton_self 1
    · exact nomatch (found : none = some c)

/-- **The rule for a plain log fails in this machine.** The last stores are `nb_linkarg(1,W,T)`, or
`nb_linkarg(1,W,X), nb_linkarg(1,X,T)`, or `nb_linkarg(1,W,T)` twice, and then `fail`. No content has a
mark. There is no cycle, neither in the store nor in what a retry finds that undoes every record. So
the marks are enough for a plain log. But this machine closes a cycle at its retry, and a walk goes
round for ever. -/
theorem plain_rule_fails : ∀ last ∈ [[wToT], [wToX, xToT], [wToT, wToT]],
    (Ref.marking String).SafeLog (bare (linked ++ last))
      ((Late.after {} (linked ++ last)).live.map Choice.mark) ∧
    ∀ met, ¬ Acc (fun q p => (Ref.marking String).Walk (bare (linked ++ last ++ [.retry])).store p q)
      (met, 1) := by
  refine List.forall_mem_cons.2 ⟨⟨⟨by decide, ?_⟩, never_ends
      (.head ⟨(.located "t" [0], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩ (.single
        ⟨(.located "w" [1], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩))⟩,
    List.forall_mem_cons.2 ⟨⟨⟨by decide, ?_⟩, never_ends
      (.head ⟨(.located "x" [2], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩ (.head
        ⟨(.located "t" [0], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩ (.single
          ⟨(.located "w" [1], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩)))⟩,
    List.forall_mem_singleton.2 ⟨⟨by decide, ?_⟩, never_ends
      (.head ⟨(.located "t" [0], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩ (.single
        ⟨(.located "w" [1], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩))⟩⟩⟩
  all_goals
    refine fun j (le : j ≤ 1) _ _ => cyclesMarked_of_rank (fun v => (3 - v) % 3) ?_ _ trivial
    rintro v w ⟨c, found, _, mentions⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;>
    rcases v with _ | _ | _ | v <;>
    first
      | exact nomatch (found : (none : Option (Ref String × Bool)) = some c)
      | (obtain rfl := Option.some.inj found
         obtain rfl := List.mem_singleton.1 (mem_of_mentions mentions)
         decide)
      | (obtain rfl := Option.some.inj found
         exact absurd (mem_of_mentions mentions) List.not_mem_nil)

/-- When a reader finds another term than the computation, in a variable `v` that it can get at, a term
with a variable that is stored in another variable for good gets a mark, whatever marks there are. -/
theorem mark_of_other_term {m : Late String} {H : Heap ℕ (Ref String × Bool)} {op : Op String}
    {after : ℕ → Option (Ref String × Bool)} (same : mapped Prod.fst H = m.heap)
    (marks : m.Marks H op after) {j v w u : ℕ} {r s : Ref String} (inside : j ≤ m.live.length)
    (got : m.layered.InReach j v) (found : (m.layered.reader j).store v = some s)
    (other : m.heap.store v ≠ some s) (wrote : written m.toState op = some (w, false)) (apart : v ≠ w)
    (stored : (AssignableArguments.step m.toState op).1.heap.store w = some r)
    (mentions : Reaches (fun _ => none) r (.var u)) : after w = some (r, true) := by
  obtain ⟨c, eq, rfl⟩ := Option.map_eq_some_iff.1 ((marks.terms w).trans stored)
  obtain ⟨c', there, rfl⟩ := Option.map_eq_some_iff.1 ((AssignableArguments.Layered.finds_same
    ((AssignableArguments.Late.contents_map H).trans (congrArg m.contents same)) j v).trans found)
  have mark : c.2 = true := marks.rule w false wrote c eq (.inr ⟨rfl, ⟨u, mentions⟩, j, inside, v, got,
    apart, c', there, fun present => other (same ▸ congrArg (Option.map Prod.fst) present)⟩)
  rw [eq, ← mark]

/-- **The rule of the machine asks for a mark at each of these stores**, whatever marks there are
already: the alternative finds `W` in `T`, and `T` holds `0`. So these programs do not break it
(`marked_run`). -/
theorem stores_need_marks : ∀ p ∈ [([], wToT, 1), ([wToT], wToT, 1), ([], wToX, 1), ([wToX], xToT, 2)],
    let m := Late.after {} (linked ++ p.1)
    ∀ H after, mapped Prod.fst H = m.heap → m.Marks H p.2.1 after →
      ∃ r, after p.2.2 = some (r, true) := by
  have other : (some (.located "0" []) : Option (Ref String)) ≠ some (.located "w" [1]) := by simp
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2
    ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩⟩ <;>
  exact fun H after same marks => ⟨_, mark_of_other_term same marks (Nat.le_refl 1)
    (.reads (v := 0) (Nat.le_refl 1) (.inr ⟨1, _, rfl, .cell (.head _) .here⟩)) rfl other rfl
    (by decide) rfl (.cell (.head _) .here)⟩

/-- **The machine brings a content back with the mark that stands in the record** (`Late.carry_keeps`),
whatever mark the variable has now. There are two records of the argument of `T`. The retry undoes
the second one, and `W` is there again. -/
theorem machine_brings_mark_back (mark now : Bool) (after : ℕ → Option (Ref String × Bool)) :
    let m := Late.after {} (linked ++ [wToT])
    let H : Heap ℕ (Ref String × Bool) := ⟨fun v => (m.heap.store v).map (·, now),
      [⟨0, none⟩, ⟨0, some (.located "w" [1], mark)⟩]⟩
    mapped Prod.fst H = m.heap ∧
    (m.carry .retry after H).store 0 = some (.located "w" [1], mark) := by
  intro m H
  refine ⟨congrArg₂ MarkedUndoLog.Logged.mk (funext fun v => ?_) rfl,
    (Late.carry_keeps (e := ⟨0, []⟩) (own := 0) rfl rfl after H 0).trans rfl⟩
  exact (Option.map_map ..).trans Option.map_id'

/-! ## With the marks of the rule -/

/-- After the retry the computation can get at the argument of `W`, through what is kept and through
the argument of `T`. -/
theorem reaches_w {m : Late String} (kept : m.kept 1 = some (.located "t" [0]))
    (held : m.heap.store 0 = some (.located "w" [1])) : m.layered.InReach 0 1 := by
  refine .reads (Nat.zero_le _) ?_
  rw [AssignableArguments.View.reader_zero]
  exact .inr ⟨1, _, kept, .cell (.head _) (.bound held (.cell (.head _) .here))⟩

/-- **With the marks of the rule the walks end** after the same programs. There are such marks, and
with any of them every walk from the argument of `W` ends, whatever marked contents it has met. So a
collector may not lose the marks: without them this is the heap in which a walk goes round for ever. -/
theorem walks_end_with_marks : ∀ last ∈ [[wToT], [wToX, xToT], [wToT, wToT]],
    let ops := linked ++ last ++ [.retry]
    let Marks := fun K => Late.MarkedRun {} ⟨fun _ => none, []⟩ ops (Late.outs {} ops)
      (Late.after {} ops) K []
    (∃ K, Marks K) ∧ ∀ K, Marks K → mapped Prod.fst K = (Late.after {} ops).heap ∧
      ∀ met, Acc (fun q p => (Ref.marking String).Walk K.store p q) (met, 1) := by
  have ends (ops) (got : (Late.after {} ops).layered.InReach 0 1) :
      let Marks := fun K => Late.MarkedRun {} ⟨fun _ => none, []⟩ ops (Late.outs {} ops)
        (Late.after {} ops) K []
      (∃ K, Marks K) ∧ ∀ K, Marks K → mapped Prod.fst K = (Late.after {} ops).heap ∧
        ∀ met, Acc (fun q p => (Ref.marking String).Walk K.store p q) (met, 1) := by
    have run := Late.Run.of_run {} ops []
    rw [List.append_nil] at run
    exact ⟨run.exists_marked .empty ⟨fun _ => none, []⟩ rfl, fun K marked => ⟨(marked_run marked).1,
      fun met => marked_run_walks_end marked 0 (Nat.zero_le _) met 1 got⟩⟩
  exact List.forall_mem_cons.2 ⟨ends _ (reaches_w rfl rfl), List.forall_mem_cons.2
    ⟨ends _ (reaches_w rfl rfl), List.forall_mem_singleton.2 (ends _ (reaches_w rfl rfl))⟩⟩

/-- **The rule asks for more marks than are needed, in this machine too.** After `nb_linkarg(1,W,X)`
with a mark, `nb_linkarg(1,X,T)` needs none. For the alternative the way from `T` back to `X` goes
through `W`, and there is a mark. So the exact condition holds (`Late.Safe.write_iff`). The rule asks
for a mark because the alternative finds `W` in `T`. -/
theorem one_mark_is_enough :
    let m := Late.after {} (linked ++ [wToX])
    ∃ H after, m.Safe H ∧ Leaves m.toState H.store xToT after ∧
      after 2 = some (.located "t" [0], false) ∧ ¬ m.Marks H xToT after ∧
      (m.step xToT).Safe (m.carry xToT after H) := by
  have before : (Late.after {} linked).Safe (bare linked) := by
    refine ⟨mapped_marked false _, fun j (le : j ≤ 1) v _ =>
      cyclesMarked_of_rank (fun v => 1 - v) ?_ v trivial⟩
    rintro v w ⟨c, found, _, mentions⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;>
    rcases v with _ | _ | _ | v <;>
    first
      | exact nomatch (found : (none : Option (Ref String × Bool)) = some c)
      | (obtain rfl := Option.some.inj found
         obtain rfl := List.mem_singleton.1 (mem_of_mentions mentions)
         decide)
      | (obtain rfl := Option.some.inj found
         exact absurd (mem_of_mentions mentions) List.not_mem_nil)
  have noted : (Late.after {} linked).Noted := .after .empty linked
  have allocated := Late.allocated_after (F := String) {} linked
  have safe := before.step noted allocated (op := wToX) fun free => .of_lasting
    (leaves_marking (fun v => congrArg (fun H => H.store v) before.same) free true)
    (fun w wrote c found _ => by
      rw [marking_written wrote] at found
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
      rfl) fun w wrote => by cases wrote
  have leaves := leaves_marking (op := xToT) (fun v => congrArg (fun H => H.store v) safe.same) id false
  refine ⟨_, _, safe, leaves, rfl, fun marks => ?_, ?_⟩
  · obtain ⟨r, eq⟩ := stores_need_marks ([wToX], xToT, 2) (.tail _ (.tail _ (.tail _ (.head _)))) _ _
      safe.same marks
    cases eq
  · refine (safe.write_iff (noted.step _) (noted.allocated_step allocated _) leaves (w := 2)
      (undone := false) rfl).2 fun j (le : j ≤ 1) _ _ c found back => absurd back
        (not_leadsBack (known := (· < 2)) (fun u mentions => ?_) (fun v w lt edge => ?_) (by decide))
    · obtain rfl := Option.some.inj found
      exact List.mem_singleton.1 (mem_of_mentions mentions) ▸ Nat.zero_lt_two
    · obtain ⟨c', found', free, mentions⟩ := edge
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;>
      rcases v with _ | _ | v <;>
      first
        | exact absurd lt (Nat.not_lt.2 (Nat.le_add_left 2 v))
        | (obtain rfl := Option.some.inj found'
           exact absurd (mem_of_mentions mentions) List.not_mem_nil)
        | (obtain rfl := Option.some.inj found'
           exact (free rfl).elim)
        | (obtain rfl := Option.some.inj found'
           exact List.mem_singleton.1 (mem_of_mentions mentions) ▸ Nat.one_lt_two)

/-- **When no alternative is open, only what leads back needs a mark.** In
`T = t(_), W = w(_), nb_linkarg(1,T,W), nb_linkarg(1,W,T)` the first store needs none, and the second
one closes the circle. -/
theorem without_alternatives :
    let ops : List (Op String) := [.build true "t" [none], .build true "w" [none]]
    let tToW : Op String := .assign false 1 0 (some 3)
    (∃ after, (Late.after {} ops).Marks (bare ops) tToW after ∧
      after 0 = some (.located "w" [1], false)) ∧
    ∀ after, (Late.after {} (ops ++ [tToW])).Marks (bare (ops ++ [tToW])) wToT after →
      after 1 = some (.located "t" [0], true) := by
  intro ops tToW
  refine ⟨⟨_, .of_no_alternative rfl (leaves_marking (fun v => congrArg (fun H => H.store v)
    (mapped_marked false (Late.after {} ops).heap)) id false) fun w undone wrote c found back => ?_,
      rfl⟩, fun after marks => ?_⟩
  · cases wrote
    obtain rfl := Option.some.inj found
    refine absurd back (not_leadsBack_of_unmentioned (fun mentions => ?_) fun v c' found' => ?_)
    · exact absurd (List.mem_singleton.1 (mem_of_mentions mentions)) (by decide)
    · match v, found' with
      | 0, found' | 1, found' | _ + 2, found' =>
        exact nomatch (found' : (none : Option (Ref String × Bool)) = some c')
  · have terms : (after 1).map Prod.fst = some (.located "t" [0]) := marks.terms 1
    obtain ⟨c, eq, term⟩ := Option.map_eq_some_iff.1 terms
    have mentions : Reaches (fun _ => none) c.1 (.var 0) := term ▸ .cell (.head _) .here
    have mark : c.2 = true := marks.rule 1 false rfl c eq (.inl ⟨0, mentions, .single
      ⟨(.located "w" [1], false), rfl, Bool.false_ne_true, .cell (.head _) .here⟩⟩)
    rw [eq, ← mark, ← term]

/-- After `nb_linkarg(1,W,T)` and the retry nobody can get at `X` any more, whose argument is the
variable 2. -/
theorem only_two : ∀ j v,
    ((Late.after {} (linked ++ [wToT])).step .retry).layered.InReach j v → v < 2 := by
  have within {f : String} {u : ℕ} (lt : u < 2) :
      (Ref.located f [u] : Ref String).Within (· < 2) fun _ => True :=
    .located (List.forall_mem_singleton.2 ⟨lt, trivial⟩)
  exact AssignableArguments.Controls.below_of_last (e := ⟨0, []⟩) rfl
    (fun
      | 0, _, found => nomatch (found : (none : Option (Ref String)) = some _)
      | 1, _, found => Option.some.inj found ▸ within Nat.zero_lt_two
      | _ + 2, _, found => nomatch (found : (none : Option (Ref String)) = some _)) nofun
    fun
      | 0, _, _, found => Option.some.inj found ▸ within Nat.one_lt_two
      | 1, _, _, found => Option.some.inj found ▸ within Nat.zero_lt_two

/-- **The retry may use its freedom, and the marks go along.** The frontier may go back to 2, and
everything from the first store for good on is undone (`Late.retryFrom`). In what is left the walks
end. -/
theorem free_retry_with_marks :
    let ops := linked ++ [wToT, .retry]
    let m := (Late.after {} (linked ++ [wToT])).retryFrom 1 2
    ((Late.after {} ops).next = 3 ∧ m.next = 2) ∧
    ∃ K, Late.MarkedRun {} ⟨fun _ => none, []⟩ ops (Late.outs {} ops) m K [] ∧
      ∀ met, Acc (fun q p => (Ref.marking String).Walk K.store p q) (met, 1) := by
  intro ops m
  obtain ⟨H, run⟩ := (Late.Run.of_run {} (linked ++ [wToT]) [.retry]).exists_marked .empty
    ⟨fun _ => none, []⟩ rfl
  have whole := run.trans (.retryFrom (P := 1) (f := 2) (.after .empty _) (marked_run run).1 rfl rfl
    (Nat.zero_le 2) (.inr ⟨(1, 3), by decide, Nat.zero_le _, Nat.le_refl _, Nat.le_succ _⟩) only_two
    .done)
  exact ⟨⟨rfl, rfl⟩, _, whole, fun met =>
    marked_run_walks_end whole 0 (Nat.zero_le _) met 1 (reaches_w rfl rfl)⟩

/-- **A collection moves the marks along.** After the retry it loses the argument of `X`. In what it
leaves the walks end. -/
theorem collected_with_marks :
    let ops := linked ++ [wToT, .retry]
    (Late.after {} ops).next = 3 ∧ ∃ m K, m.next = 2 ∧
      Late.MarkedRun {} ⟨fun _ => none, []⟩ ops (Late.outs {} ops) m K [] ∧
      ∀ met v, m.layered.InReach 0 v →
        Acc (fun q p => (Ref.marking String).Walk K.store p q) (met, v) := by
  intro ops
  obtain ⟨H, run⟩ := (Late.Run.of_run {} ops []).exists_marked .empty ⟨fun _ => none, []⟩ rfl
  obtain ⟨retained, _, _, stay, _, collect⟩ := Late.Noted.exists_marked_compact
    (.after .empty ops) (Late.allocated_after {} ops) (marked_run run).1
  have two : retained = Finset.range 2 := Finset.ext fun v => (stay v).trans
    ⟨fun ⟨j, got⟩ => Finset.mem_range.2 (only_two j v got), fun mem => ⟨0, ?_⟩⟩
  · have whole := run.trans (collect .done)
    exact ⟨rfl, _, _, (congrArg Finset.card two).trans (Finset.card_range 2), whole,
      marked_run_walks_end whole 0 (Nat.zero_le _)⟩
  · match v, Finset.mem_range.1 mem with
    | 0, _ => exact .reads (Nat.zero_le _) (.inr ⟨1, _, rfl, .cell (.head _) .here⟩)
    | 1, _ => exact reaches_w rfl rfl

end Mettapedia.Machines.MarkedCycles.Controls
