module

public import Mettapedia.Machines.AssignableArguments.ForgottenRegisters
public import Mettapedia.Machines.CellHeapPacking
public import Mathlib.Data.List.Sigma

/-!
# Moving variables and dropping records, and runs with collections

`State.compact` does what `Collected` allows. What is marked goes to a new place, in the old order,
and a record may go unless it is the oldest of its variable above the mark of an alternative that
reads the variable (`KeepsOldest`). No variable is replaced by its content.

* `compact_runs_alike`: after it every program in the region goes on as it would have. This holds
  for every marking that has all that some reader reads. The marking is given, not computed;
  `ConstructorContextMarking` computes one for another heap.
* `Marked.reads`: one pass finds enough, from the registers and the kept values through the store
  and through the old contents in the log.
* `KeepsOldest.of_intervals`: the oldest record of each variable in each interval between marks will
  do. Nobody has to know for this what an alternative reads.
* `exists_compact`: every sound state has such a collection that leaves only what some reader reads,
  on the first places and in the old order. The arguments of a term stay next to each other if all
  of them stay (`rank_block`).
* `collections_run_alike`: a program in the region may be collected any number of times on the way,
  each time from the registers that the rest of it mentions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u

variable {F : Type u}

/-! ## What the collector makes -/

mutual

/-- The term with its variables moved. -/
def Ref.move (place : ℕ → ℕ) : Ref F → Ref F
  | .var v => .var (place v)
  | .shared f args => .shared f (moveAll place args)
  | .located f cells => .located f (cells.map place)

/-- `args.map (Ref.move place)`, by recursion on the list. -/
def moveAll (place : ℕ → ℕ) : List (Ref F) → List (Ref F)
  | [] => []
  | r :: rest => r.move place :: moveAll place rest

end

theorem moveAll_eq_map (place : ℕ → ℕ) (args : List (Ref F)) :
    moveAll place args = args.map (Ref.move place) := by
  induction args with
  | nil => rfl
  | cons r rest ih => rw [moveAll, ih, List.map_cons]

/-- When nothing moves, a term stays as it is. -/
theorem Ref.move_id : ∀ r : Ref F, r.move id = r
  | .var _ => rfl
  | .located f cells => congrArg (Ref.located f) (List.map_id cells)
  | .shared f args => by
    rw [Ref.move, moveAll_eq_map]
    refine congrArg (Ref.shared f) ((List.map_congr_left fun r mem => ?_).trans (List.map_id args))
    exact Ref.move_id r
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem mem
  simp only [Ref.shared.sizeOf_spec]
  omega

/-- The records that `takes` selects by their position and their variable. The first record has the
position `start`. -/
def selected {α : Type*} (takes : ℕ → ℕ → Bool) (start : ℕ) (log : List ((_ : ℕ) × α)) :
    List ((_ : ℕ) × α) :=
  ((log.zipIdx start).filter fun p => takes p.2 p.1.1).map Prod.fst

/-- The records at the positions that `keeps` selects, moved: each variable goes to its place, and
each content becomes what `move` makes of it. The first record has the position `start`. -/
def compactLog {C C' : Type*} (move : C → C') (keeps : ℕ → Bool) (place : ℕ → ℕ) (start : ℕ)
    (log : List ((_ : ℕ) × Option C)) : List ((_ : ℕ) × Option C') :=
  (selected (fun n _ => keeps n) start log).map fun record =>
    ⟨place record.1, record.2.map move⟩

/-- An alternative with its registers moved. Its mark lies above what is left of the records that it
lay above. -/
def Choice.compact (log : Log F) (keeps : ℕ → Bool) (place : ℕ → ℕ) (e : Choice F) : Choice F :=
  ⟨(compactLog (Ref.move place) keeps place 0 (log.take e.mark)).length,
    e.regs.map (Ref.move place)⟩

/-- **What the collector makes of `c`.** Every variable that stays is at its place, with its content
moved; the log has the selected records, moved; and the registers are moved. `back` finds the
variable that a place has. -/
def State.compact (c : State F) (keeps : ℕ → Bool) (place back : ℕ → ℕ) (next : ℕ) : State F where
  next := next
  heap := ⟨fun p => (c.heap.store (back p)).map (Ref.move place),
    compactLog (Ref.move place) keeps place 0 c.heap.log⟩
  regs := c.regs.map (Ref.move place)
  kept k := (c.kept k).map (Ref.move place)
  live := c.live.map (Choice.compact c.heap.log keeps place)
  location p := c.location (back p)

/-- **A marking in one pass**: from all registers and kept values through the contents of the store
and through the old contents in the log. It has all that any reader reads (`Marked.reads`), and the
log is never cut back for it. -/
structure Marked (c : State F) (stays : ℕ → Bool) : Prop where
  regs : ∀ r ∈ c.regs, r.Within (stays · = true) (stays · = true)
  live : ∀ e ∈ c.live, ∀ r ∈ e.regs, r.Within (stays · = true) (stays · = true)
  kept : ∀ k r, c.kept k = some r → r.Within (stays · = true) (stays · = true)
  store : ∀ v r, stays v = true → c.heap.store v = some r →
    r.Within (stays · = true) (stays · = true)
  log : ∀ record ∈ c.heap.log, stays record.1 = true → ∀ r, record.2 = some r →
    r.Within (stays · = true) (stays · = true)

/-- **Which records have to stay**: for each alternative and each variable that it reads, the oldest
one above its mark. -/
def KeepsOldest (c : State F) (keeps : ℕ → Bool) : Prop :=
  ∀ e ∈ c.live, ∀ n record, e.mark ≤ n → c.heap.log[n]? = some record →
    Reads (c.alternative e) (.var record.1) →
    (∀ m older, e.mark ≤ m → m < n → c.heap.log[m]? = some older → older.1 ≠ record.1) →
    keeps n = true

section Compact

variable {c : State F} {stays keeps : ℕ → Bool} {place back : ℕ → ℕ} {next : ℕ} {r : Ref F}

/-- **It is enough to keep the oldest record of each variable in each interval between marks**, as
`MarkedUndoLog.Logged.coalesceIntervals` does: a record may go when an older one of its variable has
no mark between the two. Nobody has to know for this what an alternative reads. -/
theorem KeepsOldest.of_intervals (first : ∀ n record, c.heap.log[n]? = some record →
    (∀ m older, m < n → c.heap.log[m]? = some older → older.1 = record.1 →
      ∃ e ∈ c.live, m < e.mark ∧ e.mark ≤ n) → keeps n = true) : KeepsOldest c keeps :=
  fun e live n record le at_n _ oldest => first n record at_n fun m older lt at_m same =>
    ⟨e, live, Nat.lt_of_not_le fun above => oldest m older above lt at_m same, le⟩

/-- **One marking pass finds all that any reader reads.** -/
theorem Marked.reads (marked : Marked c stays) (a : State F × ℕ) (mem : a ∈ readers c) (v : ℕ)
    (read : Reads a.1 (.var v)) : stays v = true := by
  have closed : (∀ v r, stays v = true → a.1.heap.store v = some r →
      r.Within (stays · = true) (stays · = true)) ∧
      ∀ r ∈ a.1.regs, r.Within (stays · = true) (stays · = true) := by
    rcases List.mem_cons.1 mem with rfl | alternative
    · exact ⟨marked.store, marked.regs⟩
    · obtain ⟨e, live, rfl⟩ := List.mem_map.1 alternative
      refine ⟨fun v r stay found => ?_, marked.live e live⟩
      rcases seen_origin found with found | ⟨record, above, rfl, old⟩
      · exact marked.store v r stay found
      · exact marked.log record (List.mem_of_mem_drop above) stay r old
  have within : (Ref.var v : Ref F).Within (stays · = true) (stays · = true) := by
    rcases read with ⟨r, at_r, reaches⟩ | ⟨k, r, found, reaches⟩
    · exact reaches.within closed.1 (closed.2 r at_r)
    · exact reaches.within closed.1 (marked.kept k r (by rw [← found, readers_kept mem]))
  cases within with
  | var stay => exact stay

/-! ## Its log -/

/-- **What a variable holds after undoing**: the content in its oldest record, or what it holds
already. -/
theorem undone_eq {α : Type*} (log : List ((_ : ℕ) × α)) (σ : ℕ → α) (v : ℕ) :
    log.foldr restore σ v = (log.dlookup v).getD (σ v) := by
  induction log with
  | nil => rfl
  | cons record rest ih =>
    obtain ⟨w, old⟩ := record
    by_cases same : v = w
    · subst same
      rw [List.dlookup_cons_eq]
      exact Function.update_self ..
    · rw [List.dlookup_cons_ne _ _ same, ← ih]
      exact Function.update_of_ne same ..

section Selected

variable {α : Type*} {takes takes' : ℕ → ℕ → Bool} {start : ℕ} {log : List ((_ : ℕ) × α)}

theorem selected_append (takes : ℕ → ℕ → Bool) (start : ℕ) (older newer : List ((_ : ℕ) × α)) :
    selected takes start (older ++ newer) =
      selected takes start older ++ selected takes (start + older.length) newer := by
  simp only [selected, List.zipIdx_append, List.filter_append, List.map_append]

theorem selected_cons (takes : ℕ → ℕ → Bool) (start : ℕ) (record : (_ : ℕ) × α)
    (rest : List ((_ : ℕ) × α)) : selected takes start (record :: rest) =
      if takes start record.1 then record :: selected takes (start + 1) rest
      else selected takes (start + 1) rest := by
  rw [selected, List.zipIdx_cons, List.filter_cons]
  split <;> rfl

theorem mem_selected {record : (_ : ℕ) × α} : record ∈ selected takes start log ↔
    ∃ n, log[n]? = some record ∧ takes (start + n) record.1 = true := by
  constructor
  · intro mem
    obtain ⟨⟨_, i⟩, chosen, rfl⟩ := List.mem_map.1 mem
    obtain ⟨at_i, takes⟩ := List.mem_filter.1 chosen
    obtain ⟨le, at_i⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 at_i
    exact ⟨i - start, at_i, by rwa [Nat.add_sub_cancel' le]⟩
  · rintro ⟨n, at_n, takes⟩
    exact List.mem_map.2 ⟨(record, start + n),
      List.mem_filter.2 ⟨List.mk_add_mem_zipIdx_iff_getElem?.2 at_n, takes⟩, rfl⟩

/-- Only what is said of the records of the log counts. -/
theorem selected_congr (same : ∀ n record, log[n]? = some record →
    takes (start + n) record.1 = takes' (start + n) record.1) :
    selected takes start log = selected takes' start log := by
  refine congrArg _ (List.filter_congr fun ⟨record, i⟩ mem => ?_)
  obtain ⟨le, at_i⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 mem
  have here := same (i - start) record at_i
  rwa [Nat.add_sub_cancel' le] at here

theorem selected_all (start : ℕ) (log : List ((_ : ℕ) × α)) :
    selected (fun _ _ => true) start log = log := by
  rw [selected, List.filter_true, List.zipIdx_map_fst]

/-- For one variable only what is said of its own records counts. -/
theorem dlookup_selected_congr {v : ℕ} (same : ∀ n, takes (start + n) v = takes' (start + n) v) :
    (selected takes start log).dlookup v = (selected takes' start log).dlookup v := by
  induction log generalizing start with
  | nil => rfl
  | cons record rest ih =>
    have rest_same := ih (start := start + 1) fun n => by
      rw [Nat.add_assoc, Nat.add_comm 1 n]; exact same (n + 1)
    rw [selected_cons, selected_cons]
    by_cases here : v = record.1
    · subst here
      rw [show takes start record.1 = takes' start record.1 from same 0]
      split
      · rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · exact rest_same
    · have skip : ∀ l : List ((_ : ℕ) × α), List.dlookup v (record :: l) = List.dlookup v l :=
        fun l => List.dlookup_cons_ne _ _ here
      split <;> split <;> simp only [skip, rest_same]

/-- Every record of the variable is selected. -/
theorem dlookup_selected_every {v : ℕ} (every : ∀ n record, log[n]? = some record → record.1 = v →
    takes (start + n) v = true) : (selected takes start log).dlookup v = log.dlookup v := by
  refine (dlookup_selected_congr (takes' := fun n w => takes n w || decide (w ≠ v)) fun n => by
    rw [decide_eq_false (not_not.2 rfl), Bool.or_false]).trans (congrArg (List.dlookup v)
      ((selected_congr fun n record at_n => ?_).trans (selected_all start log)))
  by_cases here : record.1 = v
  · rw [here, every n record at_n here, Bool.true_or]
  · rw [decide_eq_true here, Bool.or_true]

/-- No record of the variable is selected. -/
theorem dlookup_selected_none {v : ℕ} (none : ∀ n, takes (start + n) v = false) :
    (selected takes start log).dlookup v = Option.none := by
  rw [dlookup_selected_congr (takes' := fun _ _ => false) none, selected, List.filter_false]
  rfl

theorem exists_of_dlookup_selected {v : ℕ} (some : (selected takes start log).dlookup v ≠ none) :
    ∃ n, takes (start + n) v = true :=
  not_forall_not.1 fun none =>
    some (dlookup_selected_none fun n => Bool.eq_false_iff.2 (none n))

/-- Of what is selected some is selected again, whatever its position. -/
theorem selected_selected (again : ℕ → Bool) (start' : ℕ) :
    selected (fun _ v => again v) start' (selected takes start log) =
      selected (fun n v => takes n v && again v) start log := by
  induction log generalizing start start' with
  | nil => rfl
  | cons record rest ih =>
    rw [selected_cons, selected_cons (fun n v => takes n v && again v)]
    cases takes start record.1 with
    | false => exact ih start'
    | true =>
      rw [ite_eq_left rfl, selected_cons, Bool.true_and, ih]

/-- What stands between two marks. -/
theorem getElem?_between {l : List α} {n m k : ℕ} {a : α} :
    ((l.take m).drop n)[k]? = some a ↔ l[n + k]? = some a ∧ n + k < m := by
  rw [List.getElem?_drop, List.getElem?_take]
  split
  · next lt => exact ⟨fun h => ⟨h, lt⟩, And.left⟩
  · next above => exact ⟨nofun, fun h => (above h.2).elim⟩

/-- What is selected between two marks stands between the new ones. -/
theorem selected_between (takes : ℕ → ℕ → Bool) (log : List ((_ : ℕ) × α)) {n m : ℕ} (le : n ≤ m)
    (inside : m ≤ log.length) :
    ((selected takes 0 log).take (selected takes 0 (log.take m)).length).drop
        (selected takes 0 (log.take n)).length =
      selected takes n ((log.take m).drop n) := by
  have upper := selected_append takes 0 (log.take m) (log.drop m)
  have lower := selected_append takes 0 ((log.take m).take n) ((log.take m).drop n)
  rw [List.take_append_drop] at upper lower
  rw [List.take_take, Nat.min_eq_left le, List.length_take,
    Nat.min_eq_left (Nat.le_trans le inside), Nat.zero_add] at lower
  rw [upper, List.take_left' rfl, lower, List.drop_left' rfl]

/-- A selected record comes from the place that has as many selected records before it. -/
theorem getElem?_selected {n : ℕ} {record : (_ : ℕ) × α}
    (at_n : (selected takes 0 log)[n]? = some record) : ∃ i, log[i]? = some record ∧
      takes i record.1 = true ∧ n = (selected takes 0 (log.take i)).length := by
  induction log using List.reverseRecOn with
  | nil => cases at_n
  | append_singleton log last ih =>
    rw [selected_append, Nat.zero_add, List.getElem?_append] at at_n
    split at at_n
    · obtain ⟨i, at_i, taken, eq⟩ := ih at_n
      have lt := (List.getElem?_eq_some_iff.1 at_i).1
      exact ⟨i, by rwa [List.getElem?_append_left lt], taken,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt lt)]⟩
    · next above =>
      rw [selected_cons] at at_n
      split at at_n
      · next taken =>
        have at_n : [last][n - (selected takes 0 log).length]? = some record := at_n
        rw [List.getElem?_singleton] at at_n
        split at at_n
        · next zero =>
          cases at_n
          exact ⟨log.length, List.getElem?_concat_length, taken, by
            rw [List.take_left' rfl]; omega⟩
        · cases at_n
      · cases at_n

theorem length_selected_take_mono (takes : ℕ → ℕ → Bool) (log : List ((_ : ℕ) × α)) {n m : ℕ}
    (le : n ≤ m) :
    (selected takes 0 (log.take n)).length ≤ (selected takes 0 (log.take m)).length := by
  have split := selected_append takes 0 ((log.take m).take n) ((log.take m).drop n)
  rw [List.take_append_drop, List.take_take, Nat.min_eq_left le] at split
  rw [split, List.length_append]
  exact Nat.le_add_right ..

end Selected

section Moved

variable {C C' : Type*} {move : C → C'}

theorem compactLog_append (start : ℕ) (older newer : List ((_ : ℕ) × Option C)) :
    compactLog move keeps place start (older ++ newer) =
      compactLog move keeps place start older ++
        compactLog move keeps place (start + older.length) newer := by
  simp only [compactLog, selected_append, List.map_append]

/-- How many records are left goes by their number alone. -/
theorem length_compactLog {D D' : Type*} {move' : D → D'} : ∀ {start : ℕ}
    {log : List ((_ : ℕ) × Option C)} {log' : List ((_ : ℕ) × Option D)}, log.length = log'.length →
    (compactLog move keeps place start log).length = (compactLog move' keeps place start log').length
  | _, [], [], _ => rfl
  | start, _ :: _, _ :: _, same => by
    have rest := length_compactLog (move' := move') (start := start + 1) (Nat.succ.inj same)
    simp only [compactLog, List.length_map, selected_cons] at rest ⊢
    split
    · exact congrArg Nat.succ rest
    · exact rest

/-- What lies between two marks goes between the new ones. -/
theorem compactLog_between (log : List ((_ : ℕ) × Option C)) {n m : ℕ} (le : n ≤ m)
    (inside : m ≤ log.length) :
    ((compactLog move keeps place 0 log).take
        (compactLog move keeps place 0 (log.take m)).length).drop
        (compactLog move keeps place 0 (log.take n)).length =
      compactLog move keeps place n ((log.take m).drop n) := by
  simp only [compactLog, List.length_map, ← List.map_take, ← List.map_drop]
  exact congrArg _ (selected_between _ log le inside)

theorem mem_compactLog {start : ℕ} {log : List ((_ : ℕ) × Option C)} {moved : (_ : ℕ) × Option C'}
    (mem : moved ∈ compactLog move keeps place start log) :
    ∃ n record, log[n]? = some record ∧ keeps (start + n) = true ∧ place record.1 = moved.1 := by
  obtain ⟨record, chosen, rfl⟩ := List.mem_map.1 mem
  obtain ⟨n, at_n, keep⟩ := mem_selected.1 chosen
  exact ⟨n, record, at_n, keep, rfl⟩

/-- **Of the records of one variable only the oldest counts** among those that a retry takes back.
When it is kept, and nothing is kept that is not taken back, the variable gets back the same,
moved. -/
theorem dlookup_compactLog {left : ℕ → Prop} (inverse : ∀ v, left v → back (place v) = v) {v : ℕ}
    (stay : left v) {takes : ℕ → ℕ → Bool} {start : ℕ} {log : List ((_ : ℕ) × Option C)}
    (within : ∀ n record, log[n]? = some record → keeps (start + n) = true →
      left record.1 ∧ takes (start + n) record.1 = true)
    (oldest : ∀ n record, log[n]? = some record → record.1 = v → takes (start + n) v = true →
      (∀ m older, m < n → log[m]? = some older → older.1 = v → takes (start + m) v = false) →
      keeps (start + n) = true) :
    (compactLog move keeps place start log).dlookup (place v) =
      ((selected takes start log).dlookup v).map (Option.map move) := by
  induction log generalizing start with
  | nil => rfl
  | cons first rest ih =>
    have shift : ∀ n, start + (n + 1) = start + 1 + n := fun n => by omega
    have rest_eq (passed : first.1 = v → takes start v = false) := ih (start := start + 1)
      (fun n record at_n => shift n ▸ within (n + 1) record at_n)
      fun n record at_n eq takes first_one => by
        rw [← shift] at takes ⊢
        refine oldest (n + 1) record at_n eq takes fun m older lt at_m eq => ?_
        cases m with
        | zero => cases at_m; exact passed eq
        | succ m => rw [shift]; exact first_one m older (Nat.lt_of_succ_lt_succ lt) at_m eq
    rw [compactLog, selected_cons, selected_cons]
    by_cases here : first.1 = v
    · subst here
      cases taken : takes start first.1 with
      | true =>
        have keep : keeps start = true :=
          oldest 0 first rfl rfl taken fun m _ lt => absurd lt (Nat.not_lt_zero m)
        rw [ite_eq_left keep, ite_eq_left rfl, List.map_cons, List.dlookup_cons_eq,
          List.dlookup_cons_eq]
        rfl
      | false =>
        have drop : ¬ keeps start = true := fun keep =>
          Bool.false_ne_true (taken.symm.trans (within 0 first rfl keep).2)
        rw [ite_eq_right drop, ite_eq_right Bool.false_ne_true]
        exact rest_eq fun _ => taken
    · have same := rest_eq fun eq => (here eq).elim
      have right : (if takes start first.1 = true then first :: selected takes (start + 1) rest
          else selected takes (start + 1) rest).dlookup v =
          (selected takes (start + 1) rest).dlookup v := by
        split
        · exact List.dlookup_cons_ne _ _ (Ne.symm here)
        · rfl
      rw [right, ← same, compactLog]
      split
      · next keep =>
        have apart : place v ≠ place first.1 := fun eq => here
          ((inverse _ (within 0 first rfl keep).1).symm.trans
            ((congrArg back eq.symm).trans (inverse v stay)))
        exact List.dlookup_cons_ne _ _ apart
      · rfl

end Moved

/-- When the oldest record of `v` is kept, undoing the kept records gives `v` what undoing all of
them gives it, moved; and if there was a record of `v`, one is kept. -/
theorem compactLog_oldest (inverse : ∀ v, stays v = true → back (place v) = v)
    {σ σ' : ℕ → Option (Ref F)} {v : ℕ} (stay : stays v = true)
    (same : σ' (place v) = (σ v).map (Ref.move place)) {start : ℕ} {log : Log F}
    (within : ∀ n record, log[n]? = some record → keeps (start + n) = true →
      stays record.1 = true)
    (oldest : ∀ n record, log[n]? = some record → record.1 = v →
      (∀ m older, m < n → log[m]? = some older → older.1 ≠ v) → keeps (start + n) = true) :
    (compactLog (Ref.move place) keeps place start log).foldr restore σ' (place v) =
        (log.foldr restore σ v).map (Ref.move place) ∧
      ((∃ record ∈ log, record.1 = v) →
        ∃ record ∈ compactLog (Ref.move place) keeps place start log, record.1 = place v) := by
  have found := dlookup_compactLog (move := Ref.move place) (left := (stays · = true))
    (takes := fun _ _ => true) inverse stay
    (fun n record at_n keep => ⟨within n record at_n keep, rfl⟩)
    fun n record at_n eq _ first_one => oldest n record at_n eq fun m older lt at_m same =>
      Bool.false_ne_true (first_one m older lt at_m same).symm
  rw [selected_all] at found
  constructor
  · rw [undone_eq, undone_eq, found, same]
    cases log.dlookup v <;> rfl
  · rintro ⟨record, mem, rfl⟩
    have some : (log.dlookup record.1).isSome := List.dlookup_isSome.2 (List.mem_map_of_mem mem)
    exact List.mem_map.1 (List.dlookup_isSome.1 (by rw [found, Option.isSome_map]; exact some))

/-! ## It is a collection -/

theorem image_move (term : ℕ → Ref F) {assigns : ℕ → Prop}
    (within : r.Within (stays · = true) assigns) :
    Image (stays · = true) place term r (r.move place) := by
  induction within with
  | var stay => exact .moved stay
  | shared _ ih =>
    rw [Ref.move, moveAll_eq_map]
    refine .shared (List.length_map _).symm fun i r r' at_i at_i' => ?_
    rw [List.getElem?_map, at_i] at at_i'
    cases at_i'
    exact ih r (List.mem_of_getElem? at_i)
  | located parts => exact .located fun w mem => (parts w mem).1

/-- Every reader is an alternative: the computation finds what it would find if it were saved
now. -/
theorem readers_eq_map (c : State F) :
    readers c = (c.choice :: c.live).map fun e => (c.alternative e, e.mark) := by
  have now : c.alternative c.choice = c :=
    congrArg (fun heap => {c with heap := heap}) (Logged.rollback_length restore c.heap)
  rw [List.map_cons, now]
  rfl

theorem readers_compact (c : State F) (keeps : ℕ → Bool) (place back : ℕ → ℕ) (next : ℕ) :
    readers (c.compact keeps place back next) = (c.choice :: c.live).map fun e =>
      ((c.compact keeps place back next).alternative (e.compact c.heap.log keeps place),
        (e.compact c.heap.log keeps place).mark) := by
  have now : (c.compact keeps place back next).choice =
      c.choice.compact c.heap.log keeps place := by
    simp only [State.choice, State.compact, Choice.compact, List.take_length]
  rw [readers_eq_map, now, List.map_cons, List.map_cons]
  exact congrArg _ (List.map_map ..)

/-- **To mark, move and drop records in this way is a collection**, when all that some reader reads
is marked and the places are in the order of the variables. -/
theorem collected_compact (reads : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → stays v = true)
    (inverse : ∀ v, stays v = true → back (place v) = v)
    (order : ∀ v w, stays v = true → stays w = true → v < w → place v < place w)
    (inside : ∀ v, stays v = true → place v < next)
    (selected : ∀ n record, c.heap.log[n]? = some record → keeps n = true → stays record.1 = true)
    (oldest : KeepsOldest c keeps) (marks : (readers c).Pairwise fun a b => b.2 ≤ a.2)
    (term : ℕ → Ref F) :
    Collected c (c.compact keeps place back next) (stays · = true) place term := by
  have old := readers_eq_map c
  have new := readers_compact c keeps place back next
  rw [old, List.pairwise_map] at marks
  have inside_log : ∀ e ∈ c.choice :: c.live, e.mark ≤ c.heap.log.length :=
    List.forall_mem_cons.2 ⟨Nat.le_refl _, (List.pairwise_cons.1 marks).1⟩
  have oldest : ∀ e ∈ c.choice :: c.live, ∀ n record, e.mark ≤ n → c.heap.log[n]? = some record →
      Reads (c.alternative e) (.var record.1) →
      (∀ m older, e.mark ≤ m → m < n → c.heap.log[m]? = some older → older.1 ≠ record.1) →
      keeps n = true := List.forall_mem_cons.2 ⟨fun n _ le at_n =>
    absurd (List.getElem?_eq_some_iff.1 at_n).1 (Nat.not_lt.2 le), oldest⟩
  have reads : ∀ e ∈ c.choice :: c.live, ∀ v, Reads (c.alternative e) (.var v) → stays v = true :=
    fun e mem => reads (c.alternative e, e.mark) (old ▸ List.mem_map_of_mem mem)
  have image : ∀ e ∈ c.choice :: c.live, ∀ {r : Ref F}, Reads (c.alternative e) r →
      Image (stays · = true) place term r (r.move place) := fun e mem _ read =>
    image_move term (read.within.mono (reads e mem) fun _ _ h => h)
  -- The records between two marks, before and after.
  have between : ∀ e ∈ c.choice :: c.live, ∀ e' : Choice F, e'.mark ≤ e.mark → ∀ p,
      Recorded (c.compact keeps place back next).heap.log (e'.compact c.heap.log keeps place).mark
          (e.compact c.heap.log keeps place).mark p ↔
        ∃ record ∈ compactLog (Ref.move place) keeps place e'.mark
          ((c.heap.log.take e.mark).drop e'.mark), record.1 = p := by
    intro e mem e' le p
    rw [← compactLog_between _ le (inside_log e mem)]
    rfl
  -- What an alternative finds when it undoes the records up to a newer mark, and which are kept.
  have undone : ∀ e ∈ c.choice :: c.live, ∀ (m v : ℕ), Reads (c.alternative e) (.var v) →
      ∀ {σ σ' : ℕ → Option (Ref F)}, σ' (place v) = (σ v).map (Ref.move place) →
        (compactLog (Ref.move place) keeps place e.mark
            ((c.heap.log.take m).drop e.mark)).foldr restore σ' (place v) =
          (((c.heap.log.take m).drop e.mark).foldr restore σ v).map (Ref.move place) ∧
        ((∃ record ∈ (c.heap.log.take m).drop e.mark, record.1 = v) →
          ∃ record ∈ compactLog (Ref.move place) keeps place e.mark
            ((c.heap.log.take m).drop e.mark), record.1 = place v) := by
    intro e mem m v read σ σ' same
    refine compactLog_oldest inverse (reads e mem v read) same
      (fun n record at_n => selected _ record (getElem?_between.1 at_n).1)
      fun n record at_n eq first_one => ?_
    obtain ⟨at_n, inside⟩ := getElem?_between.1 at_n
    refine oldest e mem _ record (Nat.le_add_right _ _) at_n (by rw [eq]; exact read)
      fun k older le lt at_k => ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [eq]
    exact first_one l older (Nat.lt_of_add_lt_add_left lt)
      (getElem?_between.2 ⟨at_k, Nat.lt_trans lt inside⟩)
  refine ⟨⟨order, inside, fun v left a mem read => ?_, ?_, fun k => ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [old] at mem
    obtain ⟨e, reader, rfl⟩ := List.mem_map.1 mem
    exact (left (reads e reader v read)).elim
  · rw [old, new, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro e mem
    show List.Forall₂ _ e.regs (e.regs.map _)
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun r at_r => image e mem (.inl ⟨r, at_r, .here⟩)
  · show Option.Rel _ (c.kept k) ((c.kept k).map _)
    cases found : c.kept k with
    | none => exact .none
    | some r => exact .some (image _ List.mem_cons_self (.inr ⟨k, r, found, .here⟩))
  · rw [old, new, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro e mem v stay read
    have moved : ((c.compact keeps place back next).alternative
        (e.compact c.heap.log keeps place)).heap.store (place v) =
          ((c.alternative e).heap.store v).map (Ref.move place) := by
      have base : (c.compact keeps place back next).heap.store (place v) =
          (c.heap.store v).map (Ref.move place) := by simp only [State.compact, inverse v stay]
      have moved := (undone e mem c.heap.log.length v read base).1
      rw [← compactLog_between _ (inside_log e mem) (Nat.le_refl _), List.take_length,
        List.take_length] at moved
      exact moved
    show Option.Rel _ ((c.alternative e).heap.store v) (((c.compact keeps place back
      next).alternative (e.compact c.heap.log keeps place)).heap.store (place v))
    rw [moved]
    cases found : (c.alternative e).heap.store v with
    | none => exact .none
    | some r => exact .some (image e mem (read.trans (.bound found .here)))
  · rw [old, new, List.zip_map', List.pairwise_map]
    refine marks.imp_of_mem fun {e e'} mem _ le p recorded => ?_
    obtain ⟨moved, mem, rfl⟩ := (between e mem e' le p).1 recorded
    obtain ⟨n, record, at_n, keep, eq⟩ := mem_compactLog mem
    exact ⟨record.1, selected _ record (getElem?_between.1 at_n).1 keep, eq, record,
      List.mem_of_getElem? at_n, rfl⟩
  · rw [new, List.pairwise_map]
    refine marks.imp fun {e e'} le => ?_
    have split := compactLog_append (move := Ref.move place) (keeps := keeps) (place := place) 0
      ((c.heap.log.take e.mark).take e'.mark) ((c.heap.log.take e.mark).drop e'.mark)
    rw [List.take_append_drop, List.take_take, Nat.min_eq_left le] at split
    show (compactLog (Ref.move place) keeps place 0 (c.heap.log.take e'.mark)).length ≤
      (compactLog (Ref.move place) keeps place 0 (c.heap.log.take e.mark)).length
    rw [split, List.length_append]
    exact Nat.le_add_right _ _
  · rw [KeepsRecords, old, new, List.zip_map', List.pairwise_map]
    refine marks.imp_of_mem fun {e e'} mem mem' le w _ read recorded => ?_
    exact (between e mem e' le _).2 ((undone e' mem' e.mark w read
      (σ := fun _ => none) (σ' := fun _ => none) rfl).2 recorded)

open CellHeapPacking in
/-- The retained number that has this rank. For a number that is no rank it is 0. -/
def unrank (retained : Finset ℕ) (p : ℕ) : ℕ :=
  if lt : p < retained.card then originalAddress retained ⟨p, lt⟩ else 0

open CellHeapPacking in
/-- From the rank of a retained number one gets back to the number, and the ranks lie below the
number of the retained ones. -/
theorem unrank_rank {retained : Finset ℕ} {v : ℕ} (mem : v ∈ retained) :
    unrank retained (rank retained v) = v ∧ rank retained v < retained.card := by
  obtain ⟨address, rfl⟩ := original_address_exists mem
  rw [rank_original_address]
  exact ⟨dite_eq_left address.2, address.2⟩

open CellHeapPacking in
/-- **It can be collected at any time**: every sound state has a collection (`State.compact`) in
which only those variables stay that some reader reads, on the first places, and only those records
that `KeepsOldest` asks for. The place of a variable is the number of the retained ones that are
older. So of any two the older one stays the older, and a variable lies below a number exactly when
its place lies below the number of the retained variables that lie below it. -/
theorem exists_compact (sound : Sound c) (term : ℕ → Ref F) :
    ∃ (retained : Finset ℕ) (keeps : ℕ → Bool) (back : ℕ → ℕ),
      Collected c (c.compact keeps (rank retained) back retained.card) (· ∈ retained)
        (rank retained) term ∧
      (∀ v ∈ retained, ∃ a ∈ readers c, Reads a.1 (.var v)) ∧
      (∀ p < retained.card, ∃ v ∈ retained, rank retained v = p) ∧
      (∀ v ∈ retained, ∀ n, rank retained v < rank retained n ↔ v < n) ∧
      ∀ keeps', KeepsOldest c keeps' → ∀ n, keeps n = true → keeps' n = true := by
  classical
  let retained := (Finset.range c.next).filter fun v => ∃ a ∈ readers c, Reads a.1 (.var v)
  have stay : ∀ v, v ∈ retained ↔ ∃ a ∈ readers c, Reads a.1 (.var v) := fun v =>
    Finset.mem_filter.trans ⟨And.right, fun some =>
      let ⟨a, mem, read⟩ := some
      ⟨Finset.mem_range.2 (sound.reads a mem v read).1, some⟩⟩
  let keeps := fun n => decide (∃ e ∈ c.live, ∃ record, e.mark ≤ n ∧ c.heap.log[n]? = some record ∧
    Reads (c.alternative e) (.var record.1) ∧
    ∀ m older, e.mark ≤ m → m < n → c.heap.log[m]? = some older → older.1 ≠ record.1)
  have same : (fun v => decide (v ∈ retained) = true) = (· ∈ retained) :=
    funext fun _ => propext decide_eq_true_iff
  have collected := collected_compact (stays := (decide <| · ∈ retained)) (keeps := keeps)
    (place := rank retained) (back := unrank retained) (next := retained.card)
    (fun a mem v read => decide_eq_true ((stay v).2 ⟨a, mem, read⟩))
    (fun v at_v => (unrank_rank (of_decide_eq_true at_v)).1)
    (fun v w at_v _ => (below_mark_iff (of_decide_eq_true at_v)).2)
    (fun v at_v => (unrank_rank (of_decide_eq_true at_v)).2)
    (fun n record at_n keep => by
      obtain ⟨e, live, record', _, at_n', read, _⟩ := of_decide_eq_true keep
      obtain rfl := Option.some.inj (at_n.symm.trans at_n')
      exact decide_eq_true ((stay _).2 ⟨_, alternative_mem live, read⟩))
    (fun e live n record le at_n read first =>
      decide_eq_true ⟨e, live, record, le, at_n, read, first⟩) sound.marks term
  rw [same] at collected
  refine ⟨retained, keeps, unrank retained, collected, fun v => (stay v).1,
    fun p lt => ⟨_, original_kept retained ⟨p, lt⟩, rank_original_address retained ⟨p, lt⟩⟩,
    fun v mem n => below_mark_iff mem, fun keeps' oldest n keep => ?_⟩
  obtain ⟨e, live, record, le, at_n, read, first⟩ := of_decide_eq_true keep
  exact oldest e live n record le at_n read first

open CellHeapPacking in
/-- **The arguments of a term stay next to each other**, as they were when it was built
(`State.locate_range`): neighbours that all stay go to neighbouring places. -/
theorem rank_block {retained : Finset ℕ} (n k : ℕ) (all : ∀ v ∈ List.range' n k, v ∈ retained) :
    (List.range' n k).map (rank retained) = List.range' (rank retained n) k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ] at all ⊢
    obtain ⟨here, all⟩ := List.forall_mem_cons.1 all
    have split : retained.filter (· < n + 1) = insert n (retained.filter (· < n)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨kept, lt | rfl⟩
        · exact .inr ⟨kept, lt⟩
        · exact .inl rfl
      · rintro (rfl | ⟨kept, lt⟩)
        · exact ⟨here, .inr rfl⟩
        · exact ⟨kept, .inl lt⟩
    have next : rank retained (n + 1) = rank retained n + 1 := by
      rw [rank, split, Finset.card_insert_of_notMem (by simp), rank]
    rw [List.map_cons, ih (n + 1) all, next, List.range'_succ]

end Compact

/-- **After such a collection every program in the region goes on as it would have.** -/
theorem compact_runs_alike (before ops : List (Op F)) (stays keeps : ℕ → Bool)
    (place back : ℕ → ℕ) (next : ℕ) : let c := after {} before
    StoresSettled {} (before ++ ops) →
    (∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → stays v = true) →
    (∀ v, stays v = true → back (place v) = v) →
    (∀ v w, stays v = true → stays w = true → v < w → place v < place w) →
    (∀ v, stays v = true → place v < next) →
    (∀ n record, c.heap.log[n]? = some record → keeps n = true → stays record.1 = true) →
    KeepsOldest c keeps → outs c ops = outs (c.compact keeps place back next) ops :=
  fun settled reads inverse order inside selected oldest =>
    collected_runs_alike before ops _ _ _ Ref.var settled (collected_compact reads inverse order
      inside selected oldest (Sound.empty.after settled.left).marks _)

/-! ## Any number of collections -/

/-- **A run with collections**: with the program `ops` still to run, `c` gives the outputs `out` and
comes to `d` with `rest` still to run. Between two operations the state may forget registers that
the rest of the program never mentions, and it may be collected. -/
inductive Collecting : State F → List (Op F) → List (Out F) → State F → List (Op F) → Prop
  | done {c : State F} {rest : List (Op F)} : Collecting c rest [] c rest
  | next {c d : State F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      Collecting (step c op).1 ops out d rest →
      Collecting c (op :: ops) ((step c op).2 :: out) d rest
  | forget {c c' d : State F} {gone : Gone} {ops rest : List (Op F)} {out : List (Out F)} :
      Spares gone ops → Forgotten gone c c' → Collecting c' ops out d rest →
      Collecting c ops out d rest
  | collect {c c' d : State F} {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F}
      {ops rest : List (Op F)} {out : List (Out F)} : Collected c c' stays place term →
      Collecting c' ops out d rest → Collecting c ops out d rest

/-- When the first state is sound, and the program stores for good only what is settled, the outputs
are those of the program, now and later. And the last state is sound, so that it can be collected
again (`exists_compact`). -/
theorem Collecting.runs_alike {c d : State F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : Collecting c ops out d rest) : Sound c → StoresSettled c ops →
      out ++ outs d rest = outs c ops ∧ Sound d ∧ StoresSettled d rest := by
  induction run with
  | done => exact fun sound settled => ⟨rfl, sound, settled⟩
  | @next c d op ops rest out _ ih =>
    intro sound settled
    have settled : StoresSettled c ([op] ++ ops) := settled
    obtain ⟨same, last⟩ := ih (sound.after settled.left) settled.right
    exact ⟨congrArg (_ :: ·) same, last⟩
  | forget spares forgotten _ ih =>
    intro sound settled
    obtain ⟨same, last⟩ := ih (forgotten.sound sound) (forgotten.storesSettled spares settled)
    exact ⟨same.trans (forgotten.outs_eq _ spares), last⟩
  | collect collected _ ih =>
    intro sound settled
    obtain ⟨same, last⟩ := ih (collected.sound_after sound) (collected.settled_after sound settled)
    exact ⟨same.trans (collected.runs_alike sound _ settled).symm, last⟩

/-- **However often it is collected on the way, a program in the region gives the same outputs**,
and the rest of it goes on as it would have from the state that it comes to. -/
theorem collections_run_alike (ops rest : List (Op F)) (out : List (Out F)) (d : State F)
    (settled : StoresSettled {} ops) (run : Collecting {} ops out d rest) :
    out ++ outs d rest = outs {} ops :=
  (run.runs_alike Sound.empty settled).1

end Mettapedia.Machines.AssignableArguments
