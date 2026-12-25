module

public import Mettapedia.Machines.AssignableArguments.ForgottenRegisters
public import Mettapedia.Machines.AssignableArguments.NeededRecords
public import Mettapedia.Machines.AssignableArguments.StoreControls

/-!
# Controls: collections

* Each clause of `Collected` is needed (`all_needed`): there is a state that a program makes, a
  second state that meets all the other clauses, and a program that tells the two apart.
* Two clauses still ask for more than is needed. A record of a variable that no reader reaches does
  no harm (`extra_record_harmless`). And two bound variables may change places where a collection
  could replace both by their contents (`order_asks_for_more`).
* What only forgotten registers lead to is garbage (`forgotten_is_garbage`). But an alternative may
  still read what the computation has forgotten (`forgets_alone`).
* A location must stay (`location_must_stay`), and one term must stay one (`one_term_stays_one`).
* Without the record of an assignment a later one that lasts is not undone, although every reader
  finds the same before it (`record_needed`). The exact condition says so without a program
  (`record_missing`). Programs whose assignments are all undone see no difference
  (`undone_needs_no_record`). A location that is newer than every alternative needs a record as
  well, because a value stored for good can lead the alternative to it
  (`newer_location_needs_record`).
* What is stored for good must be settled (`settled_needed`, `circle_of_unsettled`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u

variable {F : Type u}

/-! ## `Collected`, clause by clause -/

/-- The clauses of `Collected`. -/
inductive Clause
  | order | inside | uniform | registers | kept | contents | no_new_record | still_recorded | marks

/-- `Collected` with another relation in the place of `Image`, and without one of its clauses. -/
structure CollectedBut (skip : Option Clause) (image : Ref F → Ref F → Prop) (c c' : State F)
    (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) : Prop where
  order : skip ≠ some .order → ∀ v w, stays v → stays w → v < w → place v < place w
  inside : skip ≠ some .inside → ∀ v, stays v → place v < c'.next
  uniform : skip ≠ some .uniform → ∀ v, ¬ stays v → ∀ a ∈ readers c, Reads a.1 (.var v) →
    a.1.heap.store v = some (term v)
  registers : skip ≠ some .registers →
    List.Forall₂ (fun a a' => List.Forall₂ image a.1.regs a'.1.regs) (readers c) (readers c')
  kept : skip ≠ some .kept → ∀ k, Option.Rel image (c.kept k) (c'.kept k)
  contents : skip ≠ some .contents →
    List.Forall₂ (fun a a' => ∀ v, stays v → Reads a.1 (.var v) →
      Option.Rel image (a.1.heap.store v) (a'.1.heap.store (place v))) (readers c) (readers c')
  no_new_record : skip ≠ some .no_new_record →
    ((readers c).zip (readers c')).Pairwise fun (a, a') (b, b') =>
      ∀ w', Recorded c'.heap.log b'.2 a'.2 w' →
        ∃ w, stays w ∧ place w = w' ∧ Recorded c.heap.log b.2 a.2 w
  still_recorded : skip ≠ some .still_recorded → KeepsRecords c c' place
  marks : skip ≠ some .marks → (readers c').Pairwise fun a b => b.2 ≤ a.2

/-- Nothing else was changed. -/
theorem collected_iff {c c' : State F} {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F} :
    Collected c c' stays place term ↔
      CollectedBut none (Image stays place term) c c' stays place term :=
  ⟨fun h => ⟨fun _ => h.order, fun _ => h.inside, fun _ => h.uniform, fun _ => h.registers,
    fun _ => h.kept, fun _ => h.contents, fun _ => h.no_new_record, fun _ => h.still_recorded,
    fun _ => h.marks⟩,
  fun h => ⟨⟨h.order nofun, h.inside nofun, h.uniform nofun, h.registers nofun, h.kept nofun,
    h.contents nofun, h.no_new_record nofun, h.marks nofun⟩, h.still_recorded nofun⟩⟩

/-- Without this clause `collected_runs_alike` is false. -/
def Needed (skip : Clause) : Prop :=
  ∃ (before ops : List (Op String)) (c' : State String) (stays : ℕ → Prop) (place : ℕ → ℕ)
    (term : ℕ → Ref String), StoresSettled {} (before ++ ops) ∧
      CollectedBut (some skip) (Image stays place term) (after {} before) c' stays place term ∧
      outs (after {} before) ops ≠ outs c' ops

/-! ### Each clause is needed -/

section Needed

/-- The constant `1`. -/
abbrev one : Ref String := .located "1" []

theorem image_constant {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F} {f : F} :
    Image stays place term (.located f []) (.located f []) := .located (cells := []) nofun

/-- A computation that holds and finds only variables and constants can assign nothing. -/
theorem assigns_nothing {c : State F}
    (closed : ∀ v r, c.heap.store v = some r → r.Within (fun _ => True) fun _ => False)
    (regs : ∀ r ∈ c.regs, r.Within (fun _ => True) fun _ => False) (kept : ∀ k, c.kept k = none)
    (w : ℕ) : ¬ Assigns c w := by
  rintro ⟨f, cells, mem, read⟩
  have within : (Ref.located f cells : Ref F).Within (fun _ => True) fun _ => False := by
    rcases read with ⟨s, at_s, reaches⟩ | ⟨k, s, found, _⟩
    · exact reaches.within (fun v r _ => closed v r) (regs s at_s)
    · rw [kept] at found; cases found
  cases within with
  | located parts => exact (parts w mem).2

/-- After a program in the region every variable that is read lies below the frontier. -/
theorem read_lt {ops : List (Op String)} (settled : every (settles 9) {} ops = true)
    {a : State String × ℕ} (mem : a ∈ readers (after {} ops)) {v : ℕ} (read : Reads a.1 (.var v)) :
    v < (after {} ops).next :=
  ((Sound.empty.after (storesSettled_of_settles settled)).reads a mem v read).1

/-- Two variables that change places: `X @< Y`. -/
theorem order_needed : Needed .order := by
  refine ⟨[.fresh, .fresh], [.older 0 1], {after {} [.fresh, .fresh] with regs := [.var 1, .var 0]},
    (· < 2), (1 - ·), .var, storesSettled_of_settles (n := 9) rfl,
    ⟨fun h => (h rfl).elim, fun _ v lt => Nat.lt_succ_of_le (Nat.sub_le 1 v),
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons (.cons (.moved Nat.zero_lt_two) (.cons (.moved Nat.one_lt_two) .nil)) .nil,
      fun _ _ => .none, fun _ => .cons (fun v lt _ => ?_) .nil, fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .none
    | 1, _ => exact .none
  · show ([.ok] : List (Out String)) ≠ [.no]
    decide

/-- A place that is not below the frontier is given again to the next variable. -/
theorem inside_needed : Needed .inside := by
  refine ⟨[.fresh], [.fresh, .same 0 1], {after {} [.fresh] with next := 0},
    (· < 1), id, .var, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun h => (h rfl).elim,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons (.cons (.moved Nat.zero_lt_one) .nil) .nil,
      fun _ _ => .none, fun _ => .cons (fun v lt _ => ?_) .nil, fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .none
  · show ([.ok, .no] : List (Out String)) ≠ [.ok, .ok]
    decide

/-- `( X = 1, … ; … )`: the computation finds `1` in `X`, the alternative finds nothing. -/
def boundInBranch : List (Op String) := [.fresh, .save, const "1", .bind 0 1]

/-- `X` is replaced by `1` for both. -/
def replacedForBoth : State String :=
  {after {} boundInBranch with
    heap := ⟨fun _ => none, []⟩, regs := [one, one], live := [⟨0, [one]⟩]}

theorem uniform_needed : Needed .uniform := by
  have nothing : ∀ w, ¬ Assigns (after {} boundInBranch) w := by
    refine assigns_nothing (fun v r found => ?_) ?_ fun _ => rfl
    · match v, found with
      | 0, found => cases found; exact .located nofun
      | _ + 1, found => cases found
    · exact List.forall_mem_cons.2 ⟨.var trivial, List.forall_mem_singleton.2 (.located nofun)⟩
  refine ⟨boundInBranch, [.retry, .look 0], replacedForBoth, fun _ => False, id, fun _ => one,
    storesSettled_of_settles (n := 9) rfl,
    ⟨nofun, nofun, fun h => (h rfl).elim,
      fun _ => .cons (.cons (.replaced nofun image_constant) (.cons image_constant .nil))
        (.cons (.cons (.replaced nofun image_constant) .nil) .nil),
      fun _ _ => .none, fun _ => .cons nofun (.cons nofun .nil), fun _ => List.pairwise_pair.2 ?_,
      fun _ => List.pairwise_pair.2 fun w assigns => (nothing w assigns).elim,
      fun _ => List.pairwise_pair.2 (Nat.le_refl 0)⟩, ?_⟩
  · rintro w' ⟨_, mem, _⟩
    cases mem
  · show ([.ok, .free] : List (Out String)) ≠ [.ok, .term "1" 0]
    decide

theorem registers_needed : Needed .registers := by
  refine ⟨[.fresh], [.look 0], {after {} [.fresh] with regs := []},
    (· < 1), id, .var, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun _ _ lt => lt,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim, fun h => (h rfl).elim,
      fun _ _ => .none, fun _ => .cons (fun v lt _ => ?_) .nil, fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .none
  · show ([.free] : List (Out String)) ≠ [.no]
    decide

theorem kept_needed : Needed .kept := by
  refine ⟨[.fresh, .put 0 0], [.get 0], {after {} [.fresh, .put 0 0] with kept := fun _ => none},
    (· < 1), id, .var, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun _ _ lt => lt,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons (.cons (.moved Nat.zero_lt_one) .nil) .nil, fun h => (h rfl).elim,
      fun _ => .cons (fun v lt _ => ?_) .nil, fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .none
  · show ([.ok] : List (Out String)) ≠ [.no]
    decide

theorem contents_needed : Needed .contents := by
  refine ⟨[.fresh, const "1", .bind 0 1], [.look 0],
    {after {} [.fresh, const "1", .bind 0 1] with heap := ⟨fun _ => none, []⟩},
    (· < 1), id, .var, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun _ _ lt => lt,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons (.cons (.moved Nat.zero_lt_one) (.cons image_constant .nil)) .nil,
      fun _ _ => .none, fun h => (h rfl).elim, fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..⟩, ?_⟩
  show ([.term "1" 0] : List (Out String)) ≠ [.free]
  decide

/-- `A = count(0), ( … ; … )`. -/
def counterSaved : List (Op String) := count0 ++ [.save]

/-- The state after it with a record that nobody made. -/
def counterRecorded : State String :=
  {after {} counterSaved with
    heap := ⟨(after {} counterSaved).heap.store, [⟨0, some (.located "0" [])⟩]⟩}

/-- `A = count(0), ( nb_setarg(1,A,5), fail ; … )`: with the record the assignment is undone, though
every reader found the same. -/
theorem no_new_record_needed : Needed .no_new_record := by
  have regs : List.Forall₂ (Image (· < 1) id fun _ => one) [.located "0" [], .located "count" [0]]
      [.located "0" [], .located "count" [0]] :=
    .cons image_constant (.cons (.located (cells := [0]) fun w mem => by
      rw [List.mem_singleton.1 mem]; exact Nat.zero_lt_one) .nil)
  refine ⟨counterSaved, [const "5", .assign false 1 0 (some 2), .retry, .arg 1 0, .look 2],
    counterRecorded, (· < 1), id, fun _ => one, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun _ _ lt => lt,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons regs (.cons regs .nil), fun _ _ => .none,
      fun _ => .cons (fun v lt _ => ?_) (.cons (fun v lt _ => ?_) .nil), fun h => (h rfl).elim,
      fun _ => List.pairwise_pair.2 ?_, fun _ => List.pairwise_pair.2 (Nat.zero_le 1)⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .some image_constant
  · match v, lt with
    | 0, _ => exact .some image_constant
  · rintro w _ _ ⟨_, mem, _⟩
    cases mem
  · show ([.ok, .ok, .ok, .ok, .term "5" 0] : List (Out String)) ≠
      [.ok, .ok, .ok, .ok, .term "0" 0]
    decide

/-- `A = count(0), ( setarg(1,A,1), setarg(1,A,0), … ; … )`. -/
def setTwice : List (Op String) :=
  count0 ++ [.save, const "1", .assign true 1 0 (some 2), .assign true 1 0 (some 0)]

/-- The state after it without the records of the two assignments. -/
def unrecorded : State String :=
  {after {} setTwice with heap := ⟨(after {} setTwice).heap.store, []⟩}

theorem sound_setTwice : Sound (after {} setTwice) :=
  Sound.empty.after (storesSettled_of_settles (n := 9) rfl)

/-- `nb_setarg(1,A,5), fail`, and then a look at the argument. -/
def assignLasting : List (Op String) :=
  [const "5", .assign false 1 0 (some 3), .retry, .arg 1 0, .look 2]

/-- **A record is needed where every reader finds the same.** After `assignLasting` the argument is
`0` with the records, as in `record_kept`, and `5` without them. -/
theorem record_needed :
    SameViews (after {} setTwice) unrecorded (· < 1) id (fun _ => .located "0" []) ∧
    StoresSettled {} (setTwice ++ assignLasting) ∧
    outs (after {} setTwice) assignLasting = [.ok, .ok, .ok, .ok, .term "0" 0] ∧
    outs unrecorded assignLasting = [.ok, .ok, .ok, .ok, .term "5" 0] := by
  refine ⟨sameViews_of_same (c' := unrecorded) (fun a mem v read => read_lt rfl mem read) rfl
    (.cons ⟨rfl, fun _ _ => rfl⟩ (.cons ⟨rfl, fun v _ => ?_⟩ .nil))
    (List.pairwise_pair.2 fun w recorded => ?_) (List.pairwise_pair.2 (Nat.le_refl 0)) _,
    storesSettled_of_settles (n := 9) rfl, rfl, rfl⟩
  · match v with
    | 0 => rfl
    | _ + 1 => rfl
  · obtain ⟨_, mem, _⟩ := recorded
    cases mem

/-- **The exact condition tells without a program** (`collected_runs_alike_iff`). The computation can
assign the location, the alternative reads it, and the second state has no record of it between the
two. So some program in the region tells the two states apart. -/
theorem record_missing :
    ¬ KeepsRecords (after {} setTwice) unrecorded id ∧
    ∃ ops, StoresSettled {} (setTwice ++ ops) ∧
      outs (after {} setTwice) ops ≠ outs unrecorded ops := by
  have missing : ¬ KeepsRecords (after {} setTwice) unrecorded id := fun records => by
    obtain ⟨_, mem, _⟩ := List.pairwise_pair.1 records 0
      ⟨"count", [0], .head _, .inl ⟨_, .tail _ (.head _), .here⟩⟩
      (.inl ⟨_, .tail _ (.head _), .cell (.head _) .here⟩)
      ⟨⟨0, some (.located "0" [])⟩, .head _, rfl⟩
    cases mem
  obtain ⟨views, settled, _⟩ := record_needed
  refine ⟨missing, by_contra fun none => ?_⟩
  exact missing ((collected_runs_alike_iff setTwice _ _ _ _ settled.left views).1 fun ops settled =>
    by_contra fun apart => none ⟨ops, settled, apart⟩)

theorem still_recorded_needed : Needed .still_recorded := by
  obtain ⟨views, settled, left, right⟩ := record_needed
  refine ⟨setTwice, assignLasting, unrecorded, (· < 1), id, fun _ => .located "0" [], settled,
    ⟨fun _ => views.order, fun _ => views.inside, fun _ => views.uniform, fun _ => views.registers,
      fun _ => views.kept, fun _ => views.contents, fun _ => views.no_new_record,
      fun h => (h rfl).elim, fun _ => views.marks⟩, ?_⟩
  rw [left, right]
  decide

/-- `X, ( Y, ( Y = 1, … ; … ) ; … )`: two alternatives, both saved with an empty log. -/
def twoSaved : List (Op String) := [.fresh, .save, .fresh, .save, const "1", .bind 1 2]

/-- The older alternative has the higher mark. -/
def crossed : State String :=
  {after {} twoSaved with live := [⟨0, [.var 0, .var 1]⟩, ⟨1, [.var 0]⟩]}

theorem marks_needed : Needed .marks := by
  have moved0 : Image (· < 2) id (fun _ => one) (.var 0) (.var 0) := .moved Nat.zero_lt_two
  have moved1 : Image (· < 2) id (fun _ => one) (.var 1) (.var 1) := .moved Nat.one_lt_two
  -- The older alternative reads the first variable only.
  have older : ¬ Reads ((after {} twoSaved).alternative ⟨0, [.var 0]⟩) (.var 1) := by
    rintro (⟨r, mem, reaches⟩ | ⟨k, r, found, _⟩)
    · rw [List.mem_singleton.1 mem] at reaches
      cases reaches with
      | bound found => cases found
    · cases found
  refine ⟨twoSaved, [.retry, const "1", .bind 0 2, .retry, .look 0], crossed,
    (· < 2), id, fun _ => one, storesSettled_of_settles (n := 9) rfl,
    ⟨fun _ _ _ _ _ lt => lt, fun _ _ lt => lt,
      fun _ v out a mem read => (out (read_lt rfl mem read)).elim,
      fun _ => .cons (.cons moved0 (.cons moved1 (.cons image_constant .nil)))
        (.cons (.cons moved0 (.cons moved1 .nil)) (.cons (.cons moved0 .nil) .nil)),
      fun _ _ => .none, fun _ => .cons (fun v lt _ => ?_) (.cons (fun v lt _ => ?_)
        (.cons (fun v lt read => ?_) .nil)),
      fun _ => List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩,
        List.pairwise_pair.2 ?_⟩,
      fun _ => List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩,
        List.pairwise_pair.2 ?_⟩, fun h => (h rfl).elim⟩, ?_⟩
  · match v, lt with
    | 0, _ => exact .none
    | 1, _ => exact .some image_constant
  · match v, lt with
    | 0, _ => exact .none
    | 1, _ => exact .none
  · match v, lt, read with
    | 0, _, _ => exact .none
    | 1, _, read => exact (older read).elim
  · rintro w' ⟨record, mem, rfl⟩
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨1, Nat.one_lt_two, rfl, ⟨⟨1, none⟩, .head _, rfl⟩⟩
  · rintro w' ⟨_, mem, _⟩
    cases mem
  · rintro w' ⟨_, mem, _⟩
    cases mem
  · rintro w _ _ ⟨record, mem, rfl⟩
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨⟨1, none⟩, .head _, rfl⟩
  · rintro w _ read ⟨record, mem, rfl⟩
    obtain rfl := List.mem_singleton.1 mem
    exact (older read).elim
  · rintro w _ _ ⟨_, mem, _⟩
    cases mem
  · show ([.ok, .ok, .ok, .ok, .free] : List (Out String)) ≠ [.ok, .ok, .ok, .ok, .term "1" 0]
    decide

/-- **No clause can be left out.** -/
theorem all_needed (skip : Clause) : Needed skip := by
  cases skip with
  | order => exact order_needed
  | inside => exact inside_needed
  | uniform => exact uniform_needed
  | registers => exact registers_needed
  | kept => exact kept_needed
  | contents => exact contents_needed
  | no_new_record => exact no_new_record_needed
  | still_recorded => exact still_recorded_needed
  | marks => exact marks_needed

end Needed

/-! ### Clauses that ask for more than is needed -/

theorem reads_nothing {c : State F} (regs : c.regs = []) (kept : ∀ k, c.kept k = none) (t : Ref F) :
    ¬ Reads c t := by
  rintro (⟨r, mem, _⟩ | ⟨k, r, found, _⟩)
  · rw [regs] at mem; cases mem
  · rw [kept] at found; cases found

/-- `( B = _, fail ; true ), ( … ; … )`: no reader reaches the first variable. -/
def unreached : List (Op String) := [.save, .fresh, .retry, .save]

/-- The state after it with a record of that variable. -/
def extraRecord : State String :=
  {after {} unreached with heap := ⟨(after {} unreached).heap.store, [⟨0, none⟩]⟩}

/-- **`no_new_record` asks for more than is needed.** A record of a variable that no reader reaches
does no harm: no program in the region sees it. And yet no choice of moves makes the state that has
it a collection of the one that does not. -/
theorem extra_record_harmless :
    (∀ ops, StoresSettled extraRecord ops → outs (after {} unreached) ops = outs extraRecord ops) ∧
    ∀ stays place term, ¬ Collected (after {} unreached) extraRecord stays place term := by
  have nothing : ∀ a ∈ readers extraRecord, ∀ t, ¬ Reads a.1 t :=
    List.forall_mem_cons.2 ⟨reads_nothing rfl fun _ => rfl,
      List.forall_mem_singleton.2 (reads_nothing rfl fun _ => rfl)⟩
  have sound : Sound extraRecord := by
    refine ⟨fun a mem v read => (nothing a mem _ read).elim, fun e live record above => ?_,
      List.pairwise_pair.2 (Nat.zero_le 1)⟩
    obtain rfl := List.mem_singleton.1 live
    obtain rfl := List.mem_singleton.1 above
    exact Nat.zero_lt_one
  have collected : Collected extraRecord (after {} unreached) (fun _ => False) id .var := by
    refine ⟨⟨nofun, nofun, fun v _ a mem read => (nothing a mem _ read).elim,
      .cons .nil (.cons .nil .nil), fun _ => .none, .cons nofun (.cons nofun .nil),
      List.pairwise_pair.2 ?_, List.pairwise_pair.2 (Nat.le_refl 0)⟩,
      List.pairwise_pair.2 fun w _ read => (nothing _ (.tail _ (.head _)) _ read).elim⟩
    rintro w' ⟨_, mem, _⟩
    cases mem
  refine ⟨fun ops settled => (collected.runs_alike sound ops settled).symm,
    fun stays place term new => ?_⟩
  obtain ⟨_, _, _, _, mem, _⟩ :=
    List.pairwise_pair.1 new.no_new_record 0 ⟨⟨0, none⟩, .head _, rfl⟩
  cases mem

/-- A collection can replace two variables that hold constants. -/
theorem replace_two {c : State F} {x y : ℕ} {f g : F} (live : c.live = [])
    (kept : ∀ k, c.kept k = none)
    (regs : c.regs = [.var x, .var y, .located f [], .located g []])
    (at_x : c.heap.store x = some (.located f [])) (at_y : c.heap.store y = some (.located g []))
    (below : x < c.next ∧ y < c.next) :
    Sound c ∧ Collected c {regs := [.located f [], .located g [], .located f [], .located g []]}
      (fun _ => False) id fun v => (c.heap.store v).getD (.var v) := by
  have now : readers c = [(c, c.heap.log.length)] := by rw [readers, live]; rfl
  have found : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) →
      v < c.next ∧ ∃ h, a.1.heap.store v = some (.located h []) := by
    intro a mem v read
    rw [now] at mem
    obtain rfl := List.mem_singleton.1 mem
    have closed : ∀ w r, w = x ∨ w = y → c.heap.store w = some r →
        r.Within (fun w => w = x ∨ w = y) fun _ => True := by
      rintro w r (rfl | rfl) found
      · cases at_x.symm.trans found; exact .located nofun
      · cases at_y.symm.trans found; exact .located nofun
    rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, _⟩
    · have start : r.Within (fun w => w = x ∨ w = y) fun _ => True := by
        rw [regs] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact .var (.inl rfl)
        · exact .var (.inr rfl)
        · exact .located nofun
        · exact .located nofun
      cases reaches.within closed start with
      | var read =>
        rcases read with rfl | rfl
        · exact ⟨below.1, f, at_x⟩
        · exact ⟨below.2, g, at_y⟩
    · rw [kept] at found; cases found
  refine ⟨⟨fun a mem v read => ?_, fun e mem => ?_, ?_⟩,
    ⟨⟨nofun, nofun, fun v _ a mem read => ?_, ?_, fun k => ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨lt, h, at_v⟩ := found a mem v read
    exact ⟨lt, [v], _, .bound at_v .located⟩
  · rw [live] at mem; cases mem
  · rw [now]; exact List.pairwise_singleton ..
  · obtain ⟨_, h, at_v⟩ := found a mem v read
    rw [now] at mem
    obtain rfl := List.mem_singleton.1 mem
    rw [at_v]; rfl
  · rw [now]
    refine .cons ?_ .nil
    show List.Forall₂ _ c.regs _
    rw [regs]
    refine .cons (.replaced nofun ?_) (.cons (.replaced nofun ?_)
      (.cons image_constant (.cons image_constant .nil)))
    · rw [at_x]; exact image_constant
    · rw [at_y]; exact image_constant
  · rw [kept]; exact .none
  · rw [now]; exact .cons nofun .nil
  · rw [now]; exact List.pairwise_singleton ..
  · exact List.pairwise_singleton ..
  · rw [KeepsRecords, now]; exact List.pairwise_singleton ..

/-- `X = 1, Y = 2`: the variables 0 and 1. -/
def twoBound : List (Op String) := [.fresh, .fresh, const "1", const "2", .bind 0 2, .bind 1 3]

/-- The state after it with the two variables exchanged. -/
def exchangedBound : State String :=
  {after {} twoBound with
    heap.store := fun v =>
      if v = 1 then some one else if v = 0 then some (.located "2" []) else none
    regs := [.var 1, .var 0, one, .located "2" []]}

/-- **`order` asks for more than is needed.** When two variables are bound and a collection could
replace both, no program in the region can tell that they have changed places, and yet no choice of
moves makes the one state a collection of the other. -/
theorem order_asks_for_more :
    (∀ ops, StoresSettled (after {} twoBound) ops → StoresSettled exchangedBound ops →
      outs (after {} twoBound) ops = outs exchangedBound ops) ∧
    ∀ stays place term, ¬ Collected (after {} twoBound) exchangedBound stays place term := by
  obtain ⟨sound, left⟩ := replace_two (c := after {} twoBound) (x := 0) (y := 1) rfl (fun _ => rfl)
    rfl rfl rfl ⟨Nat.zero_lt_two, Nat.one_lt_two⟩
  obtain ⟨sound', right⟩ := replace_two (c := exchangedBound) (x := 1) (y := 0) rfl (fun _ => rfl)
    rfl rfl rfl ⟨Nat.one_lt_two, Nat.zero_lt_two⟩
  refine ⟨runs_alike_of_common left right sound sound', fun stays place term collected => ?_⟩
  -- A variable that holds a constant can only stay if its image is a variable.
  have moved : ∀ v p f, (after {} twoBound).heap.store v = some (.located f []) →
      Ref.var v ∈ (after {} twoBound).regs → Image stays place term (.var v) (.var p) →
      stays v ∧ place v = p := by
    intro v p f at_v mem image
    generalize eq : Ref.var p = r' at image
    cases image with
    | moved stay => exact ⟨stay, (Ref.var.inj eq).symm⟩
    | replaced left image =>
      have same := Option.some.inj (at_v.symm.trans
        (collected.uniform v left _ (.head _) (.inl ⟨_, mem, .here⟩)))
      rw [← same, ← eq] at image
      cases image
  cases collected.registers with
  | cons regs _ => cases regs with
    | cons first rest => cases rest with
      | cons second _ =>
        obtain ⟨stay₀, eq₀⟩ := moved 0 1 "1" rfl (.head _) first
        obtain ⟨stay₁, eq₁⟩ := moved 1 0 "2" rfl (.tail _ (.head _)) second
        have lt := collected.order 0 1 stay₀ stay₁ Nat.zero_lt_one
        rw [eq₀, eq₁] at lt
        exact absurd lt (Nat.not_lt_zero 1)

/-! ## Locations and terms -/

/-- `A = count(X), X = 1`: registers 1 and 0. The variable `X` is the location. -/
def boundLocation : List (Op String) := countX ++ [const "1", .bind 0 2]

/-- Replace the location by its content wherever it is not an argument. -/
def replacedElsewhere : State String :=
  {after {} boundLocation with regs := [one, .located "count" [0], one]}

/-- Replace the location by its content in the term. -/
def replacedInTerm : State String :=
  {after {} boundLocation with regs := [one, .shared "count" [one], one]}

/-- **A location must stay.** Every reader finds `1` in the location. Replace it by its content
everywhere but in the term, or in the term as well; both are all that `Collected` asks, but for that
one clause of `Image`. `nb_setarg(1,A,2)` then no longer reaches `X`, or not even `A`. -/
theorem location_must_stay :
    let later := [const "2", .assign false 1 0 (some 3), .look 0, .arg 1 0, .look 4]
    let image := Image (fun _ => False) id fun _ => one
    CollectedBut none
      (fun r r' => image r r' ∨ ∃ f cells, r = .located f cells ∧ r' = .located f cells)
      (after {} boundLocation) replacedElsewhere (fun _ => False) id (fun _ => one) ∧
    CollectedBut none
      (fun r r' => image r r' ∨ ∃ f cells, r = .located f cells ∧
        r' = .shared f (cells.map fun _ => one))
      (after {} boundLocation) replacedInTerm (fun _ => False) id (fun _ => one) ∧
    StoresSettled {} (boundLocation ++ later) ∧
    outs (after {} boundLocation) later = [.ok, .ok, .term "2" 0, .ok, .term "2" 0] ∧
    outs replacedElsewhere later = [.ok, .ok, .term "1" 0, .ok, .term "2" 0] ∧
    outs replacedInTerm later = [.ok, .unnamed, .term "1" 0, .ok, .term "1" 0] := by
  intro later image
  have uniform : ∀ v, ¬ False → ∀ a ∈ readers (after {} boundLocation), Reads a.1 (.var v) →
      a.1.heap.store v = some one := by
    intro v _ a mem read
    obtain rfl := Nat.lt_one_iff.1 (read_lt (ops := boundLocation) rfl mem read)
    obtain rfl := List.mem_singleton.1 mem
    rfl
  have constant : image one one := image_constant
  have variable_ : image (.var 0) one := .replaced nofun constant
  refine ⟨⟨nofun, nofun, fun _ => uniform, fun _ => ?_, fun _ _ => .none, fun _ => .cons nofun .nil,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton ..⟩,
    ⟨nofun, nofun, fun _ => uniform, fun _ => ?_, fun _ _ => .none, fun _ => .cons nofun .nil,
      fun _ => List.pairwise_singleton .., fun _ => List.pairwise_singleton ..,
      fun _ => List.pairwise_singleton ..⟩, storesSettled_of_settles (n := 9) rfl, rfl, rfl, rfl⟩
  all_goals exact .cons (.cons (.inl variable_)
    (.cons (.inr ⟨_, _, rfl, rfl⟩) (.cons (.inl constant) .nil))) .nil

/-- `A = count(0), B = A`: registers 1 and 2. -/
def oneTwice : List (Op String) := count0 ++ [.put 0 1, .get 0]

/-- A copy of the term for each of the two registers. -/
def copiedTwice : State String :=
  {after {} oneTwice with
    next := 2
    heap := ⟨fun v => if v < 2 then some (.located "0" []) else none, []⟩
    regs := [.located "0" [], .located "count" [0], .located "count" [1]]
    location := (· < 2)}

/-- **One term must stay one.** A collector that forgets that it has moved a term already makes two
of it, and a program that asks whether they are the same tells the difference. -/
theorem one_term_stays_one :
    outs (after {} oneTwice) [.same 1 2, .arg 1 0, .look 3, .arg 2 0, .look 4] =
      [.ok, .ok, .term "0" 0, .ok, .term "0" 0] ∧
    outs copiedTwice [.same 1 2, .arg 1 0, .look 3, .arg 2 0, .look 4] =
      [.no, .ok, .term "0" 0, .ok, .term "0" 0] ∧
    ∀ stays place term, ¬ Collected (after {} oneTwice) copiedTwice stays place term :=
  ⟨rfl, rfl, fun stays place term collected =>
    absurd (collected_runs_alike oneTwice [.same 1 2] _ stays place term
      (storesSettled_of_settles (n := 9) rfl) collected) (show [Out.ok] ≠ [Out.no] by decide)⟩

/-! ## What may be forgotten -/

/-- **What only forgotten registers lead to is garbage.** As long as a register leads to it, a free
variable has to stay. When the rest of the program never mentions this register, the variable can
go, and the program goes on as it would have (`forgotten_runs_alike`). -/
theorem forgotten_is_garbage :
    let c : State String := after {} [.fresh]
    let empty : State String := {regs := [one]}
    (∀ c' stays place term, Collected c c' stays place term → 0 < c'.next) ∧ empty.next = 0 ∧
    ∀ ops, StoresSettled {} ([.fresh] ++ ops) → Spares (fun _ => True, []) ops →
      outs c ops = outs empty ops := by
  refine ⟨fun c' stays place term collected => ?_, rfl, fun ops settled spares =>
    forgotten_runs_alike [.fresh] ops _ {after {} [.fresh] with regs := [one]} _ (fun _ => False) id
      .var settled spares (.intro ⟨rfl, fun x => .inr ⟨trivial, ?_⟩⟩ .nil)
      ⟨⟨nofun, nofun, fun v _ a mem read => ?_, .cons (.cons image_constant .nil) .nil,
        fun _ => .none, .cons nofun .nil, List.pairwise_singleton .., List.pairwise_singleton ..⟩,
        List.pairwise_singleton ..⟩⟩
  · by_cases stay : stays 0
    · exact Nat.zero_lt_of_lt (collected.inside 0 stay)
    · cases collected.uniform 0 stay _ (.head _) (.inl ⟨_, .head _, .here⟩)
  · match x with
    | 0 => exact fun r at_x => by cases at_x; rfl
    | _ + 1 => exact fun r at_x => by cases at_x
  · obtain rfl := List.mem_singleton.1 mem
    rcases read with ⟨r, mem, reaches⟩ | ⟨_, _, found, _⟩
    · obtain rfl := List.mem_singleton.1 mem
      exact absurd rfl reaches.not_fixed
    · cases found

/-- `T = f(1), ( … ; … )`: register 1. -/
def withTerm : List (Op String) := [const "1", .build true "f" [some 0], .save]

/-- The computation has forgotten both registers, and the alternative has not. -/
def withoutTerm : State String := {after {} withTerm with regs := [one, one]}

/-- **What the computation has forgotten an alternative may still read.** The program looks at the
term after the retry only, so it spares what is gone and goes on as it would have. It would not if
the alternative had forgotten the term as well, nor if it looked at it before the retry. -/
theorem forgets_alone :
    let c := after {} withTerm
    let gone : Gone := (fun _ => True, [fun _ => False])
    let now : List (Op String) := [.look 1]
    let later := [.fresh, .retry] ++ now
    Forgotten gone c withoutTerm ∧ Spares gone later ∧
    outs c later = [.ok, .ok, .term "f" 1] ∧ outs withoutTerm later = [.ok, .ok, .term "f" 1] ∧
    outs {withoutTerm with live := [⟨0, [one, one]⟩]} later = [.ok, .ok, .term "1" 0] ∧
    ¬ Spares gone now ∧
    outs c now = [.term "f" 1] ∧ outs withoutTerm now = [.term "1" 0] := by
  refine ⟨.intro ⟨rfl, fun x => .inr ⟨trivial, fun r at_x => ?_⟩⟩
    (.cons ⟨rfl, fun _ => .inl rfl⟩ .nil), ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · match x with
    | 0 => cases at_x; rfl
    | 1 => cases at_x; rfl
    | _ + 2 => cases at_x
  · simp [Spares, Op.along, Op.mentions]
  · simp [Spares, Op.mentions]

/-! ## Which records are needed -/

/-- **Programs that assign only so that a retry undoes it**, and keep only what is settled, see no
difference between the two. -/
theorem undone_needs_no_record (ops : List (Op String))
    (settled : StoresSettled (after {} setTwice) ops)
    (undone : ∀ op ∈ ops, ∀ x i y, op ≠ .assign false x i y) :
    outs (after {} setTwice) ops = outs unrecorded ops :=
  record_needed.1.runs_alike_of_undone sound_setTwice ops settled undone

/-- `A = f(0), ( nb_linkarg(1,A,count(0)), arg(1,A,B), setarg(1,B,1), … ; … )`. -/
def newerLocation : List (Op String) :=
  [const "0", .build true "f" [some 0], .save, .build true "count" [some 0],
    .assign false 1 0 (some 2), .arg 1 0, const "1", .assign true 3 0 (some 4)]

/-- **A location that is newer than the alternative needs a record too.** The alternative finds the
new term in `A`, because it was stored for good. So once a term with a variable was stored for good,
a variable that is newer than every alternative may need one. -/
theorem newer_location_needs_record :
    let c := after {} newerLocation
    let later := [.retry, .arg 1 0, .arg 2 0, .look 3]
    StoresSettled {} newerLocation ∧ c.live.map (·.mark) = [0] ∧
    c.heap.log = [⟨1, some (.located "0" [])⟩] ∧
    outs c later = [.ok, .ok, .ok, .term "0" 0] ∧
    outs {c with heap := ⟨c.heap.store, []⟩} later = [.ok, .ok, .ok, .term "1" 0] :=
  ⟨storesSettled_of_settles (n := 9) rfl, rfl, rfl, rfl, rfl⟩

/-! ## What is stored for good must be settled -/

/-- `( A = f(X), X = 1, … ; … )`. -/
def boundSince : List (Op String) := [.save, .build true "f" [none], const "1", .bind 0 2]

/-- The alternative does not read `X`, so the record of its binding may go. -/
def withoutBinding : State String :=
  {after {} boundSince with heap := ⟨(after {} boundSince).heap.store, []⟩}

/-- `nb_linkval(g,A), fail`, and then a look at the argument of what `g` holds. -/
def keepUnsettled : List (Op String) := [.put 0 1, .retry, .get 0, .arg 0 0, .look 1]

/-- **A collection may forget the record of a binding that a retry undoes; a value stored for good
that contains the variable then tells.** It keeps `f(X)`, and the retry frees `X` only where the
record is. -/
theorem settled_needed :
    StoresSettled {} boundSince ∧
    Collected (after {} boundSince) withoutBinding (· < 1) id (fun _ => .located "1" []) ∧
    ¬ StoresSettled (after {} boundSince) keepUnsettled ∧
    outs (after {} boundSince) keepUnsettled = [.ok, .ok, .ok, .ok, .free] ∧
    outs withoutBinding keepUnsettled = [.ok, .ok, .ok, .ok, .term "1" 0] := by
  have settled : StoresSettled {} boundSince := storesSettled_of_settles (n := 9) rfl
  have older : ∀ t, ¬ Reads ((after {} boundSince).alternative ⟨0, []⟩) t :=
    reads_nothing rfl fun _ => rfl
  have views : SameViews (after {} boundSince) withoutBinding (· < 1) id
      (fun _ => .located "1" []) := by
    refine sameViews_of_same (c' := withoutBinding) (fun a mem v read => read_lt rfl mem read) rfl
      (.cons ⟨rfl, fun _ _ => rfl⟩ (.cons ⟨rfl, fun v read => (older _ read).elim⟩ .nil))
      (List.pairwise_pair.2 ?_) (List.pairwise_pair.2 (Nat.zero_le 0)) _
    rintro w ⟨_, mem, _⟩
    cases mem
  have collected : Collected (after {} boundSince) withoutBinding (· < 1) id
      (fun _ => .located "1" []) :=
    ⟨views, List.pairwise_pair.2 fun _ _ read _ => (older _ read).elim⟩
  have left : outs (after {} boundSince) keepUnsettled = [.ok, .ok, .ok, .ok, .free] := rfl
  have right : outs withoutBinding keepUnsettled = [.ok, .ok, .ok, .ok, .term "1" 0] := rfl
  refine ⟨settled, collected, fun later => ?_, left, right⟩
  have alike := collected.runs_alike (Sound.empty.after settled) _ later
  rw [left, right] at alike
  simp at alike

/-- **`deref_settles` needs its hypothesis.** `cyclic` stores a variable for good that is not
settled. After the retry its two variables refer to each other, and `deref` stops at one of them
that is not free. -/
theorem circle_of_unsettled :
    ¬ StoresSettled {} cyclic ∧ .var 0 ∈ (after {} cyclic).regs ∧
    (after {} cyclic).deref (.var 0) = .var 0 ∧
    (after {} cyclic).heap.store 0 = some (.var 1) ∧
    (after {} cyclic).heap.store 1 = some (.var 0) := by
  have found : (after {} cyclic).heap.store 0 = some (.var 1) := rfl
  refine ⟨fun settled => ?_, .head _, rfl, found, rfl⟩
  have free := deref_settles cyclic settled _ 0 (.head _) rfl
  rw [found] at free
  cases free

end Mettapedia.Machines.AssignableArguments.Controls
