module

public import Mettapedia.Machines.MarkedCycles
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetry
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: where a cycle has to be marked

* A content that mentions its own variable needs a mark (`loop_needs_mark`).
* **A retry can close a cycle** (`retry_closes_cycle`). When the last content of the cycle is written,
  nothing leads back in the store. The cycle comes about when the retry brings an older content back.
  So the first rule is not enough for a write for good. In Prolog this is
  `T = f(g(V)), ( setarg(1,T,b), nb_setarg(1,T,V), fail ; true )` (`cyclic_after_retry`).
* A variable that the alternative finds free does not count (`free_needs_no_mark`). The rule for
  writes for good asks for more marks than are needed (`rule_not_exact`).
* A mark has to come back with its content (`mark_comes_back`).
* If a retry leaves alone what the alternative does not know, then what it knows may mention no other
  variables (`overlay_needs_closed`).
* A machine that leaves out the records of variables that no alternative knows has to drop such
  records at a cut as well. Otherwise a retry can close a cycle, and no rule for the writes helps
  (`untidy_cut_closes_cycle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MarkedCycles.Controls

open Relation (TransGen ReflTransGen)
open ObservedUndoLog (replace)
open AssignableArguments (Ref Op Out Reaches Machine Late after outs)
open AssignableArguments.Controls (const)

/-! ## Contents that list what they mention -/

/-- Contents that list the variables that they mention. The second part says whether there is a
mark. -/
def listed : Marking ℕ (List ℕ × Bool) := ⟨fun c v => v ∈ c.1, fun c => c.2 = true⟩

/-- **A content that mentions its own variable needs a mark**: `X = f(X)`. -/
theorem loop_needs_mark (mark : Bool) :
    listed.CyclesMarked (Function.update (fun _ => none) 0 (some ([0], mark))) ↔ mark = true := by
  refine (cyclesMarked_update_iff .empty).trans ⟨fun rule => rule _ rfl ⟨0, .head _, .refl⟩, ?_⟩
  rintro marked c eq _
  cases eq
  exact marked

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

theorem safe_saved : listed.Safe saved [0] :=
  Marking.Safe.empty.run (M := listed) (q := (saved, [0])) (.tail (.single (.new 0 (some ([1], false))
    nofun nofun fun c eq => by cases eq; exact fun mem => nomatch List.mem_singleton.1 mem)) .save)

theorem safe_assigned : listed.Safe assigned [0] :=
  safe_saved.write_iff.2 fun c eq ⟨_, mentions, _⟩ => by cases eq; cases mentions

/-- **A retry can close a cycle.** `nb_setarg(1,T,V)` writes a content that leads back to `V` neither
in the store nor through a new variable, so the first rule asks for no mark. But the alternative finds
`g(V)` in the argument of `f`, and there the way back is. Without a mark the cycle that the retry
closes has none, and a walk over it never ends. With a mark all is well. -/
theorem retry_closes_cycle :
    ¬ listed.LeadsBack assigned.store 1 ([0], false) ∧
    (atRetry assigned 0 0 = some ([1], false) ∧ assigned.store 0 = some ([], false)) ∧
    (∀ mark, listed.Safe (referred mark) [0] ↔ mark = true) ∧
    ¬ WellFounded fun q p => listed.Walk (atRetry (referred false) 0) p q := by
  refine ⟨not_leadsBack (fun mem => nomatch List.mem_singleton.1 mem)
    fun _ _ found => assigned_mentions found, ⟨rfl, rfl⟩, fun mark => ?_, fun ends => ?_⟩
  · refine safe_assigned.replace_iff.trans ⟨fun rule => rule _ rfl (.inr ⟨0, .head _, ?_, 0, .head _,
      .single ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩⟩), ?_⟩
    · exact List.forall_mem_singleton.2 (show 0 ≠ 1 by decide)
    · rintro marked c eq _
      cases eq
      exact marked
  · exact Marking.CyclesMarked.of_ends ends 0
      (.head ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩
        (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩))

/-- **A variable that was only free does not count.** `T = f(g(V)), ( V = a, nb_setval(k,h(T)), … ; … )`
binds `V`, and the alternative finds it free. What is stored for good then needs no mark. -/
theorem free_needs_no_mark :
    let bound := saved.write 1 (some ([], false))
    atRetry bound 0 1 = none ∧ bound.store 1 = some ([], false) ∧
    listed.Step (bound, [0]) (replace bound 2 (some ([0], false)), [0]) := by
  intro bound
  refine ⟨rfl, rfl, .lasting 2 _ (fun c eq => ?_) fun c _ other => ?_⟩
  · cases eq
    refine fun back => absurd back (not_leadsBack (fun mem => nomatch List.mem_singleton.1 mem)
      fun v c found mentions => ?_)
    have found : Function.update saved.store 1 (some ([], false)) v = some c := found
    by_cases here : v = 1
    · subst here
      rw [Function.update_self] at found
      cases found
      cases mentions
    · rw [Function.update_of_ne here] at found
      exact absurd (saved_mentions found mentions).2 (by decide)
  · refine absurd other (present_of_free_records (List.forall_mem_singleton.2 ?_))
    exact List.forall_mem_singleton.2 rfl

/-- **The rule for writes for good asks for more marks than are needed.** The alternative finds
another content in the argument of `f`. But what is stored now leads back to its variable in neither
store. -/
theorem rule_not_exact :
    (∃ m ∈ [0], ∃ v c, atRetry assigned m v = some c ∧ assigned.store v ≠ some c) ∧
    listed.Safe (replace assigned 2 (some ([0], false))) [0] := by
  refine ⟨⟨0, .head _, 0, ([1], false), rfl, by decide⟩, safe_assigned.replace_iff.2 fun c eq => ?_⟩
  cases eq
  have own : ¬ (2 : ℕ) ∈ [0] := fun mem => nomatch List.mem_singleton.1 mem
  rintro (back | ⟨m, mem, _, back⟩)
  · exact absurd back (not_leadsBack own fun _ _ found => assigned_mentions found)
  · cases List.mem_singleton.1 mem
    refine absurd back (not_leadsBack own fun v c found mentions => ?_)
    rw [assigned, atRetry_write (Nat.zero_le _), show atRetry saved 0 = saved.store from
      atRetry_length] at found
    exact absurd (saved_mentions found mentions).2 (by decide)

/-- **A mark has to come back with its content.** `X = f(X)` is marked. Then `setarg(1,X,b)` needs no
mark. If the retry brought the content back, but left it the mark that the variable has now, then the
cycle would have none. -/
theorem mark_comes_back :
    let loop : Heap ℕ (List ℕ × Bool) := ⟨Function.update (fun _ => none) 0 (some ([0], true)), []⟩
    let L := loop.write 0 (some ([], false))
    let apart := fun v => (atRetry L 0 v).map fun c => (c.1, ((L.store v).map Prod.snd).getD false)
    listed.CyclesMarked (atRetry L 0) ∧ ¬ listed.CyclesMarked apart := by
  intro loop L apart
  refine ⟨?_, fun cycles => cycles 0 (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩)⟩
  rw [show atRetry L 0 = atRetry loop 0 from atRetry_write (Nat.zero_le _),
    show atRetry loop 0 = loop.store from atRetry_length]
  exact (loop_needs_mark true).2 rfl

/-- **What an alternative knows may mention only what it knows.** It knows the variable 0, and finds
there a content that mentions the variable 1. It does not know this one, and that holds now a content
that mentions 0. Neither store has a cycle. -/
theorem overlay_needs_closed :
    let now := Function.update (fun _ : ℕ => (none : Option (List ℕ × Bool))) 1 (some ([0], false))
    listed.CyclesMarked now ∧ listed.CyclesMarked saved.store ∧
    ¬ listed.CyclesMarked fun v => if v = 0 then saved.store v else now v := by
  intro now
  refine ⟨(cyclesMarked_update_iff .empty).2 fun c eq back => ?_, safe_saved.now, fun cycles =>
    cycles 0 (.head ⟨([1], false), rfl, Bool.false_ne_true, .head _⟩
      (.single ⟨([0], false), rfl, Bool.false_ne_true, .head _⟩))⟩
  cases eq
  exact absurd back (not_leadsBack (fun mem => nomatch List.mem_singleton.1 mem) nofun)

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
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, fun cycles => cycles 0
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
first rule, and a mark on what is stored for good, in `T`, is not on this cycle. A machine that keeps
all records, or drops those that serve no alternative, ends without a cycle: with `t(x(w(_)))` or with
`t(x(k))`. -/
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
  ⟨⟨rfl, rfl⟩, fun cycles => cycles 1 (.head ⟨.located "x" [2], rfl, not_false, .cell (.head _) .here⟩
    (.single ⟨.located "w" [1], rfl, not_false, .cell (.head _) .here⟩)), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    rfl, rfl⟩

end Mettapedia.Machines.MarkedCycles.Controls
