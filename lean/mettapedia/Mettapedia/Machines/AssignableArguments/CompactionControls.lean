module

public import Mettapedia.Machines.AssignableArguments.Compaction
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: moving variables and dropping records

* Of two records of a location the older one has to stay (`oldest_record_needed`).
* The places have to be in the order of the variables (`swapped_tells`). A program that binds the
  newer of two free variables to the older one binds the other way round after an exchange, and a
  later assignment shows it. An argument that is bound counts as well (`bound_argument_tells`).
* The order alone does not keep the arguments of a term next to each other
  (`order_does_not_keep_together`).
* A collection of any size (`real_collection`). A counter is assigned again and again under an open
  alternative, and each turn leaves a variable behind. The collected state has one variable and one
  record, and every program in the region goes on as it would have. The collection that the theorem
  finds is as small (`smallest_collection`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.CellHeapPacking (rank)

universe u

variable {F : Type u}

/-! ## Which of two records -/

/-- `A = count(0), ( setarg(1,A,1), setarg(1,A,2), … ; … )`. -/
def setThrough : List (Op String) :=
  count0 ++ [.save, const "1", .assign true 1 0 (some 2), const "2", .assign true 1 0 (some 3)]

/-- **The oldest record of a location is the one to keep.** With it alone every program in the
region goes on as with both (`compact_runs_alike`). Without it, and with the newer of the two, the
retry finds `1`, which was not there at the save. -/
theorem oldest_record_needed :
    let c := after {} setThrough
    let later := [.retry, .arg 1 0, .look 2]
    outs c later = [.ok, .ok, .term "0" 0] ∧
    KeepsOldest c (· == 0) ∧
    (∀ ops, StoresSettled {} (setThrough ++ ops) →
      outs c ops = outs (c.compact (· == 0) id id 1) ops) ∧
    ¬ KeepsOldest c (· == 1) ∧
    outs (c.compact (· == 1) id id 1) later = [.ok, .ok, .term "1" 0] := by
  have oldest : KeepsOldest (after {} setThrough) (· == 0) :=
    .of_intervals fun n record at_n first => by
    match n, at_n with
    | 0, _ => rfl
    | 1, at_n =>
      cases at_n
      obtain ⟨e, mem, lt, _⟩ := first 0 _ Nat.zero_lt_one rfl rfl
      cases List.mem_singleton.1 mem
      exact absurd lt (Nat.lt_irrefl 0)
    | _ + 2, at_n => cases at_n
  refine ⟨rfl, oldest, fun ops settled => compact_runs_alike setThrough ops (decide <| · < 1) _ _ _ _
    settled (fun a mem v read => decide_eq_true ((Sound.empty.after settled.left).reads a mem v read).1)
    (fun _ _ => rfl) (fun _ _ _ _ lt => lt) (fun _ => of_decide_eq_true) (fun n record at_n keep => ?_)
    oldest, fun oldest => ?_, rfl⟩
  · obtain rfl := beq_iff_eq.1 keep
    cases at_n
    rfl
  · have keep := oldest ⟨0, _⟩ (.head _) 0 ⟨0, some (.located "0" [])⟩ (Nat.le_refl 0) rfl
      (.inl ⟨.located "count" [0], .tail _ (.head _), .cell (.head _) .here⟩)
      fun m _ _ lt => absurd lt (Nat.not_lt_zero m)
    cases keep

/-! ## The order of the places -/

/-- `A = f(X), B = g(Y)` with the two variables exchanged. -/
def swapped : State String := (after {} twoFree).compact (fun _ => true) (1 - ·) (1 - ·) 2

/-- `X = Y`, by the rule that the newer variable refers to the older. -/
def unify (c : State String) (x y : ℕ) : Op String :=
  if outs c [.older x y] = [.ok] then .bind y x else .bind x y

/-- **The places have to be in the order of the variables.** `X = Y, nb_setarg(1,A,5), arg(1,B,Z)`:
the variable `X` is the older, `Y` refers to it, and `Z` is `5`. After the exchange `X` refers to
`Y`, and `Z` is free. The same operations on both, whichever way they bind, would not tell. -/
theorem swapped_tells :
    let c := after {} twoFree
    let later := [const "5", .assign false 1 0 (some 4), .arg 3 0, .look 5]
    outs c [.older 0 2] = [.ok] ∧ outs swapped [.older 0 2] = [.no] ∧
    outs c (unify c 0 2 :: later) = [.ok, .ok, .ok, .ok, .term "5" 0] ∧
    outs swapped (unify swapped 0 2 :: later) = [.ok, .ok, .ok, .ok, .free] ∧
    ∀ op ∈ [.bind 0 2, .bind 2 0], outs c (op :: later) = outs swapped (op :: later) := by
  refine ⟨rfl, rfl, rfl, rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩

/-- `T = f(5)` and a new `X`. -/
def holding : List (Op String) := [const "5", .build true "f" [some 0], .fresh]

/-- **An argument that is bound counts as well.** Only `X` is free here. But then
`setarg(1,T,_), arg(1,T,A), A @< X` makes the argument free again and asks for its age. -/
theorem bound_argument_tells :
    let c := after {} holding
    let later := [.assign true 1 0 none, .arg 1 0, .older 3 2]
    c.heap.store 0 = some (.located "5" []) ∧ c.heap.store 1 = none ∧
    StoresSettled {} (holding ++ later) ∧ outs c later = [.ok, .ok, .ok] ∧
    outs (c.compact (fun _ => true) (1 - ·) (1 - ·) 2) later = [.ok, .ok, .no] :=
  ⟨rfl, rfl, storesSettled_of_settles (n := 9) rfl, rfl, rfl⟩

/-- **To keep the order is not enough to keep the arguments of a term next to each other.** This
collection moves the two of `f(_,_)` to the places 0 and 2. One that packs what stays leaves them
together, whatever else stays (`rank_block`). -/
theorem order_does_not_keep_together :
    let c := after {} [.build true "f" [none, none]]
    let c' := c.compact (fun _ => true) (2 * ·) (· / 2) 3
    (∃ stays place term, Collected c c' stays place term) ∧
    c.regs[2]? = some (.located "f" [0, 1]) ∧ c'.regs[2]? = some (.located "f" [0, 2]) ∧
    ∀ retained : Finset ℕ, 0 ∈ retained → 1 ∈ retained →
      [0, 1].map (rank retained) = [rank retained 0, rank retained 0 + 1] := by
  have sound : Sound (after {} [.build true "f" [none, none]]) :=
    Sound.empty.after (storesSettled_of_settles (n := 9) rfl)
  refine ⟨⟨_, _, .var, collected_compact (stays := (decide <| · < 2))
    (fun a mem v read => decide_eq_true (sound.reads a mem v read).1)
    (fun v _ => Nat.mul_div_cancel_left v Nat.zero_lt_two) (fun v w _ _ lt => by omega)
    (fun v stay => ?_) nofun (fun _ live => by cases live) sound.marks _⟩, rfl, rfl,
    fun retained zero one => rank_block 0 2 (List.forall_mem_cons.2 ⟨zero,
      List.forall_mem_singleton.2 one⟩)⟩
  have := of_decide_eq_true stay
  omega

/-! ## A real collection -/

inductive Symbol where
  | count
  | num (n : ℕ)
  deriving DecidableEq

/-- A constant term. -/
def number (n : ℕ) : Ref Symbol := .located (.num n) []

/-- The registers `A` and the constants `1` to `made`, when the counter is the variable `w`. -/
def counterRegs (w made : ℕ) : List (Ref Symbol) :=
  number 0 :: .located .count [w] :: (List.range made).map fun k => number (k + 1)

/-- The counter `count(n)` at the variable `w` of `next`, under an open alternative, with a record
for each number of `old`. -/
def counterState (next w n made : ℕ) (old : List ℕ) : State Symbol where
  next := next
  heap := ⟨Function.update (fun _ => none) w (some (number n)),
    old.map fun k => ⟨w, some (number k)⟩⟩
  regs := counterRegs w made
  live := [⟨0, counterRegs w 0⟩]
  location := Function.update (fun _ => false) w true

/-- `( _ = f(_), fail ; true ), A = count(0), ( …`: a variable that nobody reads, the counter, and
an open alternative. -/
def start : List (Op Symbol) :=
  [.save, .fresh, .retry, const (.num 0), .build true .count [some 0], .save]

/-- `( _ = f(_), fail ; true ), setarg(1,A,k+1)`. -/
def turn (k : ℕ) : List (Op Symbol) :=
  [.save, .fresh, .retry] ++ [const (.num (k + 1)), .assign true 1 0 (some (k + 2))]

/-- The first `n` turns. -/
def turns : ℕ → List (Op Symbol)
  | 0 => []
  | n + 1 => turns n ++ turn n

/-- Nothing in it is stored for good. -/
theorem stores_turns (n : ℕ) : ∀ op ∈ start ++ turns n, op.stores = none := by
  have turn : ∀ k, ∀ op ∈ turn k, op.stores = none := fun k => by simp [turn, const, Op.stores]
  refine List.forall_mem_append.2 ⟨by simp [start, const, Op.stores], ?_⟩
  induction n with
  | zero => exact nofun
  | succ n ih => exact List.forall_mem_append.2 ⟨ih, turn n⟩

theorem length_counterRegs (w made : ℕ) : (counterRegs w made).length = made + 2 := by
  simp only [counterRegs, List.length_cons, List.length_map, List.length_range]

theorem counterRegs_succ (w made : ℕ) :
    counterRegs w made ++ [number (made + 1)] = counterRegs w (made + 1) := by
  simp only [counterRegs, List.cons_append, List.range_succ, List.map_append, List.map_cons,
    List.map_nil]

/-- What is pushed on the registers of the counter is in the next one. -/
theorem value_counter {c : State Symbol} {w made k : ℕ}
    (regs : c.regs = counterRegs w made ++ [number k]) : c.value (made + 2) = some (number k) := by
  rw [State.value, regs, ← length_counterRegs w made, List.getElem?_concat_length]
  show some (chase _ c.next _) = _
  cases c.next <;> rfl

/-- A branch that only makes a variable leaves nothing but the number. -/
theorem after_drop (c : State F) (free : c.heap.store c.next = none) :
    after c [.save, .fresh, .retry] = {c with next := c.next + 1} := by
  show ({c with
    next := c.next + 1
    heap := Logged.rollback restore ⟨Function.update c.heap.store c.next none, c.heap.log⟩
      c.heap.log.length} : State F) = _
  rw [← free, Function.update_eq_self]
  exact congrArg (fun heap => ({c with next := c.next + 1, heap := heap} : State F))
    (Logged.rollback_length restore c.heap)

/-- To assign the counter makes one record. -/
theorem after_count {next w : ℕ} (n : ℕ) (old : List ℕ) (allocated : w < next) :
    after (counterState next w n n old) [const (.num (n + 1)), .assign true 1 0 (some (n + 2))] =
      counterState next w (n + 1) (n + 1) (old ++ [n]) := by
  obtain ⟨m, rfl⟩ : ∃ m, next = m + 1 := ⟨next - 1, by omega⟩
  let c : State Symbol :=
    {counterState (m + 1) w n n old with regs := counterRegs w n ++ [number (n + 1)]}
  show ({c with heap := c.heap.write w (content c w (some (n + 2)))} : State Symbol) = _
  rw [content, Option.bind_some, value_counter (c := c) rfl]
  show ({counterState (m + 1) w (n + 1) (n + 1) (old ++ [n]) with
    regs := counterRegs w n ++ [number (n + 1)]
    heap := ⟨Function.update (Function.update (fun _ => none) w (some (number n))) w
      (some (number (n + 1))), (old.map fun k => (⟨w, some (number k)⟩ :
        (_ : ℕ) × Option (Ref Symbol))) ++ [⟨w, (Function.update (fun _ => none) w
          (some (number n)) : ℕ → Option (Ref Symbol)) w⟩]⟩} : State Symbol) = _
  rw [counterRegs_succ, Function.update_idem, Function.update_self]
  simp only [counterState, List.map_append, List.map_cons, List.map_nil]

/-- Above the frontier the counter leaves the store empty. -/
theorem counterState_free {next w : ℕ} (n made : ℕ) (old : List ℕ) (allocated : w < next) :
    (counterState next w n made old).heap.store next = none := by
  show (Function.update (fun _ => none) w (some (number n)) : ℕ → Option (Ref Symbol)) next = none
  rw [Function.update_of_ne (Nat.ne_of_gt allocated)]

/-- After `n` turns there are `n + 2` variables and `n` records of the counter, the variable 1. -/
theorem after_turns (n : ℕ) :
    after {} (start ++ turns n) = counterState (n + 2) 1 n n (List.range n) := by
  induction n with
  | zero =>
    show ({counterState 2 1 0 0 [] with
      heap := ⟨Function.update (Function.update (fun _ => none) 0 none) 1 (some (number 0)), []⟩} :
        State Symbol) = _
    rw [show Function.update (fun _ : ℕ => (none : Option (Ref Symbol))) 0 none = fun _ => none from
      Function.update_eq_self 0 _]
    rfl
  | succ n ih =>
    rw [turns, ← List.append_assoc, after_append, ih, turn, after_append,
      after_drop _ (counterState_free n n _ (by omega)), List.range_succ]
    exact after_count (next := n + 3) n _ (by omega)

/-- The collector that keeps the record at position 0 keeps none after it. -/
theorem compactLog_first {place : ℕ → ℕ} {start : ℕ} (later : 0 < start) (log : Log F) :
    compactLog (Ref.move place) (· == 0) place start log = [] :=
  List.map_eq_nil_iff.2 <| List.map_eq_nil_iff.2 <| List.filter_eq_nil_iff.2 fun _ mem keep =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le later (List.le_snd_of_mem_zipIdx mem)) (beq_iff_eq.1 keep)

/-- **What the collector makes of the counter**: one variable, at the place 0, and its oldest
record. -/
theorem compact_counterState (next w n made first : ℕ) (rest : List ℕ) :
    (counterState next w n made (first :: rest)).compact (· == 0) (fun _ => 0)
      (fun p => if p = 0 then w else w + 1) 1 = counterState 1 0 n made [first] := by
  have store : (fun p => ((counterState next w n made (first :: rest)).heap.store
      (if p = 0 then w else w + 1)).map (Ref.move fun _ => 0)) =
      Function.update (fun _ => none) 0 (some (number n)) := by
    funext p
    show ((Function.update (fun _ => none) w (some (number n)) :
      ℕ → Option (Ref Symbol)) _).map _ = _
    by_cases zero : p = 0
    · rw [ite_eq_left zero, zero, Function.update_self, Function.update_self]; rfl
    · rw [ite_eq_right zero, Function.update_of_ne zero,
        Function.update_of_ne (Nat.succ_ne_self w)]; rfl
  have log : compactLog (Ref.move fun _ => 0) (· == 0) (fun _ => 0) 0
      (counterState next w n made (first :: rest)).heap.log = [⟨0, some (number first)⟩] :=
    congrArg (List.cons (⟨0, some (number first)⟩ : (_ : ℕ) × Option (Ref Symbol)))
      (compactLog_first (place := fun _ => 0) Nat.zero_lt_one
        (rest.map fun k => ⟨w, some (number k)⟩))
  have regs : (counterState next w n made (first :: rest)).regs.map (Ref.move fun _ => 0) =
      counterRegs 0 made := by
    simp only [counterState, counterRegs, List.map_cons, List.map_map]
    rfl
  have location : (fun p => (counterState next w n made (first :: rest)).location
      (if p = 0 then w else w + 1)) = Function.update (fun _ => false) 0 true := by
    funext p
    show (Function.update (fun _ => false) w true : ℕ → Bool) _ = _
    by_cases zero : p = 0
    · rw [ite_eq_left zero, zero, Function.update_self, Function.update_self]
    · rw [ite_eq_right zero, Function.update_of_ne zero,
        Function.update_of_ne (Nat.succ_ne_self w)]
  simp only [State.compact, store, log, regs, location]
  rfl

section Counter

variable {next w n made : ℕ} {old : List ℕ}

/-- One pass marks the counter and nothing else. -/
theorem marked_counter : Marked (counterState next w n made old) (· == w) := by
  have number_within : ∀ k, (number k).Within (fun v => (v == w) = true)
      (fun v => (v == w) = true) := fun k => .located nofun
  have counter_within : ∀ made, ∀ r ∈ counterRegs w made,
      r.Within (fun v => (v == w) = true) (fun v => (v == w) = true) := fun made =>
    List.forall_mem_cons.2 ⟨number_within 0, List.forall_mem_cons.2 ⟨.located fun v mem => by
      rw [List.mem_singleton.1 mem]
      exact ⟨beq_self_eq_true w, beq_self_eq_true w⟩,
      List.forall_mem_map.2 fun k _ => number_within (k + 1)⟩⟩
  refine {
    regs := counter_within made
    live := List.forall_mem_singleton.2 (counter_within 0)
    kept := nofun
    store := fun v r stay found => ?_
    log := fun record mem _ r found => ?_ }
  · have found : (Function.update (fun _ => none) w (some (number n)) :
      ℕ → Option (Ref Symbol)) v = some r := found
    rw [beq_iff_eq.1 stay, Function.update_self] at found
    exact Option.some.inj found ▸ number_within n
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 mem
    exact Option.some.inj found ▸ number_within k

/-- Each record is one of the counter. -/
theorem record_counter {i : ℕ} {record : (_ : ℕ) × Option (Ref Symbol)}
    (at_i : (counterState next w n made old).heap.log[i]? = some record) : record.1 = w := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? at_i)
  rfl

/-- So the first one is enough. -/
theorem oldest_counter : KeepsOldest (counterState next w n made old) (· == 0) := by
  intro e mem i record _ at_i _ first
  cases List.mem_singleton.1 mem
  refine beq_iff_eq.2 (Nat.eq_zero_of_not_pos fun positive => ?_)
  have lt := Nat.lt_trans positive (List.getElem?_eq_some_iff.1 at_i).1
  have at_zero := List.getElem?_eq_getElem lt
  exact first 0 _ (Nat.le_refl 0) positive at_zero
    ((record_counter at_zero).trans (record_counter at_i).symm)

/-- **And that is a collection**, however many variables and records there were: the counter moves,
every other variable goes, and one record stays. -/
theorem collected_counter (next w n made first : ℕ) (rest : List ℕ) (term : ℕ → Ref Symbol) :
    Collected (counterState next w n made (first :: rest)) (counterState 1 0 n made [first]) (· = w)
      (fun _ => 0) term := by
  have collected := collected_compact (c := counterState next w n made (first :: rest)) (next := 1)
    marked_counter.reads (back := fun p => if p = 0 then w else w + 1) (place := fun _ => 0)
    (fun v stay => (beq_iff_eq.1 stay).symm)
    (fun v v' stay stay' lt => by
      rw [beq_iff_eq.1 stay, beq_iff_eq.1 stay'] at lt; exact absurd lt (Nat.lt_irrefl w))
    (fun _ _ => Nat.zero_lt_one) (fun _ _ at_i _ => beq_iff_eq.2 (record_counter at_i))
    oldest_counter (List.pairwise_pair.2 (Nat.zero_le _)) term
  rw [compact_counterState] at collected
  simpa only [beq_iff_eq] using collected

end Counter

/-- The counter after a collection: one variable, and the record of the `0` that it was at the
save. -/
abbrev compactCounter (n : ℕ) : State Symbol := counterState 1 0 n n [0]

/-- Read the counter, make its argument free for good, retry, and read it in the open
alternative. -/
def askCounter (n : ℕ) : List (Op Symbol) :=
  [.arg 1 0, .look (n + 2), .assign false 1 0 none, .retry, .arg 1 0, .look 2]

theorem compactCounter_answers (n : ℕ) : outs (compactCounter n) (askCounter n) =
    [.ok, .term (.num n) 0, .ok, .ok, .ok, .term (.num 0) 0] := by
  let c : State Symbol := (compactCounter n).push (number n)
  have look : (step c (.look (n + 2))).2 = .term (.num n) 0 := by
    simp only [step, value_counter (c := c) rfl]
    rfl
  exact congrArg (.ok :: · :: [.ok, .ok, .ok, .term (.num 0) 0]) look

/-- **A real collection.** After `n + 1` assignments under an open alternative there are `n + 3`
variables and `n + 1` records; the collected state has one variable and one record. Every program
in the region goes on as it would have. The counter is `n + 1`; and when its argument was made free
for good, the retry finds `0`, because the one record stayed. -/
theorem real_collection (n : ℕ) :
    let c := after {} (start ++ turns (n + 1))
    let c' := compactCounter (n + 1)
    StoresSettled {} (start ++ turns (n + 1)) ∧
    Collected c c' (· = 1) (fun _ => 0) (fun _ => number 0) ∧
    (c.next = n + 3 ∧ c.heap.log.length = n + 1) ∧ (c'.next = 1 ∧ c'.heap.log.length = 1) ∧
    (∀ ops, StoresSettled {} ((start ++ turns (n + 1)) ++ ops) → outs c ops = outs c' ops) ∧
    outs c (askCounter (n + 1)) =
      [.ok, .term (.num (n + 1)) 0, .ok, .ok, .ok, .term (.num 0) 0] := by
  intro c c'
  have eq : c = counterState (n + 3) 1 (n + 1) (n + 1) (List.range (n + 1)) := after_turns (n + 1)
  have collected : Collected c c' (· = 1) (fun _ => 0) (fun _ => number 0) := by
    rw [eq, List.range_succ_eq_map]
    exact collected_counter (n + 3) 1 (n + 1) (n + 1) 0 _ _
  have alike : ∀ ops, StoresSettled {} ((start ++ turns (n + 1)) ++ ops) →
      outs c ops = outs c' ops := fun ops all =>
    collected_runs_alike _ ops c' _ _ _ all collected
  refine ⟨storesSettled_of_none (stores_turns _) _, collected, ⟨by rw [eq]; rfl, ?_⟩, ⟨rfl, rfl⟩,
    alike, ?_⟩
  · rw [eq]
    show (List.map _ (List.range (n + 1))).length = _
    rw [List.length_map, List.length_range]
  · rw [alike _ (storesSettled_of_none (List.forall_mem_append.2 ⟨stores_turns _, by
      simp [askCounter, Op.stores]⟩) _)]
    exact compactCounter_answers (n + 1)

/-- **The collection that every sound state has is as small** (`exists_compact`): of the `n + 2`
variables at most one stays, and of the `n` records at most the oldest. -/
theorem smallest_collection (n : ℕ) (term : ℕ → Ref Symbol) :
    let c := after {} (start ++ turns n)
    ∃ (retained : Finset ℕ) (keeps : ℕ → Bool) (back : ℕ → ℕ),
      Collected c (c.compact keeps (rank retained) back retained.card) (· ∈ retained)
        (rank retained) term ∧
      retained.card ≤ 1 ∧ ∀ i, keeps i = true → i = 0 := by
  intro c
  have sound : Sound c := Sound.empty.after (storesSettled_of_none (stores_turns n) _)
  obtain ⟨retained, keeps, back, collected, read, _, _, fewest⟩ := exists_compact sound term
  have eq : c = counterState (n + 2) 1 n n (List.range n) := after_turns n
  refine ⟨retained, keeps, back, collected, ?_, fun i keep =>
    beq_iff_eq.1 (fewest _ (eq ▸ oldest_counter) i keep)⟩
  refine (Finset.card_le_card (t := {1}) fun v mem => ?_).trans_eq (Finset.card_singleton 1)
  obtain ⟨a, reader, read⟩ := read v mem
  rw [eq] at reader
  exact Finset.mem_singleton.2 (beq_iff_eq.1 (marked_counter.reads a reader v read))

end Mettapedia.Machines.AssignableArguments.Controls
