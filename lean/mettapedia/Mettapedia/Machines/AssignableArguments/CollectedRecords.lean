module

public import Mettapedia.Machines.AssignableArguments.CollectedLayers
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetry

/-!
# Collecting a log while the decision is left to the retry

A machine that decides at the retry (`Late`) may be collected between any two operations. The
collector gives the variables new places in the old order, loses garbage, drops records, and the
machine starts its notes anew. This says what is enough to keep (`Machine.Suffices`), and that the
outputs are then the same (`late_run_outs`), whatever the program stores for good.

**What can be got at.** Each reader can get at what it reads. An older reader can also get at what
the next newer one can get at, as far as it lies below its bound (`Gets`). What nobody can get at is
garbage.

**Which records stay.** A record belongs to the newest alternative whose mark it lies above
(`Belongs`). It stays (`Machine.Needed`) if

* the notes would bring it back at the retry of this alternative,
* it is the oldest such record of its variable that belongs to this alternative, and
* a reader that is newer than this alternative can get at the variable.

If only this alternative and older ones can get at the variable, then the record goes, and the
variable gets the old content at once. All other records can go as well. A record that stays keeps
its old content, and an older reader can get at what stands there. A collector that does not want to
know who can get at a variable marks once, from everything, the old contents in the log included. It
keeps every record that meets the first two conditions (`Machine.Suffices.of_marked`).

**What is left of the notes.** Only the bar. The number of each open alternative goes up to the bar,
and then all notes can go. The numbers may not go up to the frontier: a collection is no store.
A record that the notes would not bring back goes with them. Without them the retry would bring it
back, if its variable lies below the new number of its alternative.

**Runs** (`Late.Run`). Between two operations the machine may be collected, forget registers that the
rest of the program never mentions, and put its frontier higher. The outputs are those of the machine
that drops each record as soon as it serves no alternative. The same holds of the machine that drops
records, when each has gone at the next store that raises the bar (`Machine.Swept.outs_eq_tidied`).
Every program has such a run (`Machine.exists_swept`), for this machine can be collected in the same
way (`Machine.Nested.exists_compact`), and then each record serves an alternative.

**The freedom at the retry** (`Late.Noted.retryFrom`). A retry may undo *every* record from the place
of a store for good on, and put the frontier back only as far as it was at that store. Or it may undo
everything and put the frontier back to the number of the alternative. What it takes for this is that
nothing that can be got at lies at or above the new frontier. That is so if no term can be read any
more that was stored for good later (`NewestStore`). And at any time the frontier may be higher
(`Late.Run.higher`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.CellHeapPacking (rank)

universe u

variable {F C C' : Type u}

/-! ## New places -/

/-- **New places in the old order.** A variable `v` of `stays` goes to `place v`, and `back` finds it
there. A number `b` becomes `boundary b`, so that the same variables lie below it. -/
structure Places (stays : ℕ → Prop) (place back boundary : ℕ → ℕ) (frontier next : ℕ) : Prop where
  inverse : ∀ v, stays v → back (place v) = v
  level : ∀ v, stays v → ∀ b, v < b ↔ place v < boundary b
  mono : Monotone boundary
  room : boundary frontier ≤ next

theorem Places.order {stays : ℕ → Prop} {place back boundary : ℕ → ℕ} {frontier next v w : ℕ}
    (places : Places stays place back boundary frontier next) (stay : stays v) (stay' : stays w)
    (lt : v < w) : place v < place w :=
  Nat.lt_of_lt_of_le ((places.level v stay w).1 lt)
    (Nat.le_of_not_lt fun lt => Nat.lt_irrefl w ((places.level w stay' w).2 lt))

/-- **The first places will do**: each variable that stays goes to the number of those before it. -/
theorem places_rank (retained : Finset ℕ) (frontier : ℕ) :
    Places (· ∈ retained) (rank retained) (unrank retained) (rank retained) frontier retained.card :=
  ⟨fun _ mem => (unrank_rank mem).1, fun _ mem _ => (CellHeapPacking.below_mark_iff mem).symm,
    fun _ _ le => CellHeapPacking.rank_mono retained le, Finset.card_le_card (Finset.filter_subset ..)⟩

/-! ## What is enough to keep of a log -/

/-- **To whom a record belongs.** The record at the position `i` lies above the mark of the
alternative number `j + 1`, which is `e` with the number `own`, and below the marks of all newer
ones. -/
structure Belongs (live : List (Choice F)) (owns : List ℕ) (i j : ℕ) (e : Choice F) (own : ℕ) :
    Prop where
  which : live[j]? = some e
  number : owns[j]? = some own
  above : e.mark ≤ i
  below : ∀ k < j, ∀ q, live[k]? = some q → i < q.mark

/-- **What is enough to keep of a log**, when a retry takes back the records that `takes` selects.

The variables of `stays` stay. Among them is all that a reader can get at: `got j v` says it of the
reader number `j`. A variable gets the content `now` at once, and that is what the reader number
`upTo v` finds in it, if no newer reader can get at it. For `upTo v = 0` it is what the variable holds
already. The log keeps the records at the positions that `keeps` selects. -/
structure Machine.Suffices (m : Machine F) (takes : ℕ → ℕ → ℕ → ℕ → Bool) (stays : ℕ → Prop)
    (got : ℕ → ℕ → Prop) (upTo : ℕ → ℕ) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool) : Prop where
  covers : Covers m.bar m.toState.view (layersOf takes m.heap.log m.heap.log.length m.live m.own) got
  stay : ∀ j v, got j v → stays v
  first : ∀ j v, got j v → upTo v ≤ j
  content : ∀ j v, got j v → now v = (m.toState.view.reader m.bar
    (layersOf takes m.heap.log m.heap.log.length m.live m.own) (upTo v)).store v
  /-- What is kept would be taken back. -/
  taken : ∀ i j e own record, Belongs m.live m.own i j e own → m.heap.log[i]? = some record →
    keeps i = true → stays record.1 ∧ upTo record.1 ≤ j ∧ takes e.mark own i record.1 = true
  /-- And the oldest one that would be taken back is kept, of each variable. -/
  oldest : ∀ i j e own record, Belongs m.live m.own i j e own → m.heap.log[i]? = some record →
    (∃ k, got k record.1) → upTo record.1 ≤ j → takes e.mark own i record.1 = true →
    (∀ i' < i, e.mark ≤ i' → ∀ older, m.heap.log[i']? = some older → older.1 = record.1 →
      takes e.mark own i' record.1 = false) → keeps i = true

/-- **After a collection the machine goes on with the state `c'`.** The number of each alternative goes
up to the bar, and then it is moved. The bar goes down to 0. -/
def Machine.renewed (m : Machine F) (c' : State F) (boundary : ℕ → ℕ) : Machine F where
  toState := c'
  own := m.own.map fun b => boundary (max b m.bar)
  rule := m.rule

/-- **What the collector makes of the machine.** Every variable that stays is at its place, with its
content moved. The log has the records that `keeps` selects, moved. -/
def Machine.compact (m : Machine F) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool)
    (place back boundary : ℕ → ℕ) (next : ℕ) : Machine F :=
  m.renewed (State.compact {m.toState with heap := ⟨now, m.heap.log⟩} keeps place back next) boundary

/-- **The same with the decision left to the retry.** The notes are gone. -/
def Late.compact (m : Late F) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool)
    (place back boundary : ℕ → ℕ) (next : ℕ) : Late F where
  toMachine := m.toMachine.compact now keeps place back boundary next

section Collector

variable {m : Machine F} {takes again : ℕ → ℕ → ℕ → ℕ → Bool} {stays : ℕ → Prop}
  {got : ℕ → ℕ → Prop} {upTo : ℕ → ℕ} {now : ℕ → Option (Ref F)} {keeps : ℕ → Bool}
  {place back boundary : ℕ → ℕ} {next : ℕ}

/-- In a list that descends, what comes later is no higher. -/
theorem le_of_descending {l : List ℕ} (sorted : l.Pairwise fun a b => b ≤ a) {i j a b : ℕ}
    (le : i ≤ j) (at_i : l[i]? = some a) (at_j : l[j]? = some b) : b ≤ a := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_i
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 at_j
  rcases Nat.lt_or_eq_of_le le with less | rfl
  · exact List.pairwise_iff_getElem.1 sorted i j lt lt' less
  · exact Nat.le_refl _

/-- A record belongs to one alternative at most. -/
theorem Belongs.unique {live : List (Choice F)} {owns : List ℕ} {i j j' : ℕ} {e e' : Choice F}
    {own own' : ℕ} (one : Belongs live owns i j e own) (other : Belongs live owns i j' e' own') :
    j = j' ∧ e = e' ∧ own = own' := by
  rcases Nat.lt_trichotomy j j' with lt | rfl | lt
  · exact absurd one.above (Nat.not_le.2 (other.below j lt e one.which))
  · exact ⟨rfl, Option.some.inj (one.which.symm.trans other.which),
      Option.some.inj (one.number.symm.trans other.number)⟩
  · exact absurd other.above (Nat.not_le.2 (one.below j' lt e' other.which))

/-- The marks after a collection. They go by the number of the records alone. -/
theorem marks_compact (move : C → C') (keeps : ℕ → Bool) (place : ℕ → ℕ)
    {log : List ((_ : ℕ) × Option C)} {log₀ : Log F} (same : log.length = log₀.length)
    (live : List (Choice F)) : (compactLog move keeps place 0 log).length ::
        (live.map (Choice.compact log₀ keeps place)).map Choice.mark =
      (log.length :: live.map Choice.mark).map fun n =>
        (compactLog move keeps place 0 (log.take n)).length := by
  rw [List.map_cons, List.take_length, List.map_map, List.map_map]
  exact congrArg (_ :: ·) (List.map_congr_left fun e _ => length_compactLog (by
    rw [List.length_take, List.length_take, same]))

theorem Machine.Nested.compact (nested : m.Nested)
    (places : Places stays place back boundary m.next next) :
    (m.compact now keeps place back boundary next).Nested := by
  refine ⟨?_, ?_, Nat.zero_le _, ?_⟩
  · show (m.own.map _).length = (m.live.map _).length
    rw [List.length_map, List.length_map, nested.length]
  · obtain ⟨_, rest⟩ := List.pairwise_cons.1 nested.own
    exact List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun b mem =>
      (places.mono (nested.bound_le mem)).trans places.room,
      List.pairwise_map.2 (rest.imp fun le => places.mono (max_le_max_right _ le))⟩
  · refine (congrArg (List.Pairwise fun a b => b ≤ a)
      (marks_compact (Ref.move place) keeps place (log₀ := m.heap.log) rfl m.live)).mpr
        (List.pairwise_map.2 ?_)
    refine nested.marks.imp fun {n k} le => ?_
    simp only [compactLog, List.length_map]
    exact length_selected_take_mono _ _ le

/-- **What an alternative gives back after the collection**, to a variable that some reader can get
at: what it gave back before, moved. It gives nothing back when a newer reader finds this already. The
records may have contents of any kind. -/
theorem Machine.Suffices.given_back (enough : m.Suffices takes stays got upTo now keeps)
    (nested : m.Nested) (places : Places stays place back boundary m.next next)
    (low : ∀ mark own i v, takes mark own i v = true → v < max own m.bar)
    (again_eq : ∀ mark own i v, again mark own i v = decide (v < own)) (move : C → C')
    {log : List ((_ : ℕ) × Option C)} (same : log.map Sigma.fst = m.heap.log.map Sigma.fst)
    {j v : ℕ} (reached : ∃ k, got k v) {l : Layer F C} {l' : Layer F C'}
    (at_j : (layersOf takes log log.length m.live m.own)[j]? = some l) :
    let d := m.compact now keeps place back boundary next
    let log' := compactLog move keeps place 0 log
    (layersOf again log' log'.length d.live d.own)[j]? = some l' →
      l'.back (place v) = if upTo v ≤ j then (l.back v).map (Option.map move) else none := by
  intro d log' at_j'
  have length : log.length = m.heap.log.length := by
    rw [← List.length_map (f := Sigma.fst), same, List.length_map]
  have marks := nested.marks
  rw [← length] at marks
  have low := low_layersOf low l (List.mem_of_getElem? at_j)
  obtain ⟨t, e, own, at_t, at_e, at_own, rfl⟩ := layersOf_getElem? at_j
  obtain ⟨t', e', own', at_t', at_e', at_own', rfl⟩ := layersOf_getElem? at_j'
  have at_e' : (m.live.map (Choice.compact m.heap.log keeps place))[j]? = some e' := at_e'
  have at_own' : (m.own.map fun b => boundary (max b m.bar))[j]? = some own' := at_own'
  have at_t' : ((compactLog move keeps place 0 log).length ::
    (m.live.map (Choice.compact m.heap.log keeps place)).map Choice.mark)[j]? = some t' := at_t'
  rw [List.getElem?_map, at_e] at at_e'
  rw [List.getElem?_map, at_own] at at_own'
  rw [marks_compact move keeps place length, List.getElem?_map, at_t] at at_t'
  cases at_e'
  cases at_own'
  cases at_t'
  have mark : ∀ {k q}, m.live[k]? = some q →
      (log.length :: m.live.map Choice.mark)[k + 1]? = some q.mark := fun at_k =>
    List.getElem?_map.trans (congrArg (Option.map Choice.mark) at_k)
  have le : e.mark ≤ t := le_of_descending marks (Nat.le_succ j) at_t (mark at_e)
  have inside : t ≤ log.length := le_of_descending marks (Nat.zero_le j) rfl at_t
  have belongs {n : ℕ} (lt : e.mark + n < t) : Belongs m.live m.own (e.mark + n) j e own :=
    ⟨at_e, at_own, Nat.le_add_right .., fun k lt' q at_k => Nat.lt_of_lt_of_le lt
      (le_of_descending marks lt' (mark at_k) at_t)⟩
  -- The machine has a record of the same variable at each position.
  have own_record {i : ℕ} {record : (_ : ℕ) × Option C} (at_i : log[i]? = some record) :
      ∃ record', m.heap.log[i]? = some record' ∧ record'.1 = record.1 := by
    have there := congrArg (·[i]?) same
    simp only [List.getElem?_map, at_i, Option.map_some] at there
    exact Option.map_eq_some_iff.1 there.symm
  have kept := fun n record (at_n : ((log.take t).drop e.mark)[n]? = some record)
      (keep : keeps (e.mark + n) = true) =>
    have ⟨at_n, lt⟩ := getElem?_between.1 at_n
    have ⟨record', at_n', eq⟩ := own_record at_n
    eq ▸ enough.taken _ j e own record' (belongs lt) at_n' keep
  have mark_eq : (compactLog (Ref.move place) keeps place 0 (m.heap.log.take e.mark)).length =
      (compactLog move keeps place 0 (log.take e.mark)).length :=
    length_compactLog (by rw [List.length_take, List.length_take, length])
  -- After the collection the alternative gives back all the records that belong to it.
  have part : selected
      (again (compactLog move keeps place 0 (log.take e.mark)).length (boundary (max own m.bar)))
      (compactLog move keeps place 0 (log.take e.mark)).length
      (((compactLog move keeps place 0 log).take
          (compactLog move keeps place 0 (log.take t)).length).drop
        (compactLog move keeps place 0 (log.take e.mark)).length) =
      compactLog move keeps place e.mark ((log.take t).drop e.mark) := by
    rw [compactLog_between _ le inside]
    refine (selected_congr (takes' := fun _ _ => true) fun n moved at_n => ?_).trans
      (selected_all ..)
    obtain ⟨k, record, at_k, keep, eq⟩ := mem_compactLog (List.mem_of_getElem? at_n)
    obtain ⟨stay, _, taken⟩ := kept k record at_k keep
    rw [again_eq, ← eq]
    refine decide_eq_true ((places.level _ stay _).1 (low record.1 fun none => ?_))
    obtain ⟨old, at_old⟩ := Option.isSome_iff_exists.1 (List.dlookup_isSome.2
      (List.mem_map_of_mem (mem_selected.2 ⟨k, at_k, taken⟩)))
    exact nomatch none.symm.trans at_old
  have found : (compactLog move keeps place e.mark ((log.take t).drop e.mark)).dlookup
      (place v) = ((selected (fun i w => takes e.mark own i w && decide (upTo w ≤ j)) e.mark
        ((log.take t).drop e.mark)).dlookup v).map (Option.map move) := by
    refine dlookup_compactLog places.inverse (reached.elim fun k h => enough.stay k v h)
      (fun n record at_n keep => ?_) fun n record at_n eq both first => ?_
    · obtain ⟨stay, le, taken⟩ := kept n record at_n keep
      exact ⟨stay, by rw [taken, decide_eq_true le]; rfl⟩
    · subst eq
      obtain ⟨taken, before⟩ := Bool.and_eq_true_iff.1 both
      obtain ⟨at_n, lt⟩ := getElem?_between.1 at_n
      obtain ⟨record', at_n', eq⟩ := own_record at_n
      refine enough.oldest _ j e own record' (belongs lt) at_n' (eq ▸ reached)
        (eq ▸ of_decide_eq_true before) (eq ▸ taken) fun i' lt' le' older at_i' at_v => ?_
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le le'
      have inside' : e.mark + n' < log.length :=
        length ▸ (List.getElem?_eq_some_iff.1 at_i').1
      obtain ⟨older', at_older, eq'⟩ := own_record (List.getElem?_eq_getElem inside')
      obtain rfl := Option.some.inj (at_i'.symm.trans at_older)
      have none := first n' _ (Nat.lt_of_add_lt_add_left lt')
        (getElem?_between.2 ⟨List.getElem?_eq_getElem inside', Nat.lt_trans lt' lt⟩)
        (eq'.symm.trans (at_v.trans eq))
      rwa [before, Bool.and_true, ← eq] at none
  show (selected (again (compactLog (Ref.move place) keeps place 0 (m.heap.log.take e.mark)).length
    (boundary (max own m.bar))) (compactLog (Ref.move place) keeps place 0
      (m.heap.log.take e.mark)).length ((log'.take _).drop (compactLog (Ref.move place) keeps place 0
        (m.heap.log.take e.mark)).length)).dlookup (place v) =
    if upTo v ≤ j then ((selected (takes e.mark own) e.mark ((log.take t).drop e.mark)).dlookup v).map
      (Option.map move) else none
  rw [mark_eq]
  refine (congrArg (List.dlookup (place v)) part).trans (found.trans ?_)
  split
  · next le =>
    exact congrArg _ (dlookup_selected_congr fun n => by rw [decide_eq_true le, Bool.and_true])
  · next above =>
    rw [dlookup_selected_none fun n => by rw [decide_eq_false above, Bool.and_false]]
    rfl

/-- **What suffices is enough**, for every reader and all that it can get at. -/
theorem Machine.Suffices.collected (enough : m.Suffices takes stays got upTo now keeps)
    (nested : m.Nested) (places : Places stays place back boundary m.next next)
    (low : ∀ mark own i v, takes mark own i v = true → v < max own m.bar)
    (again_eq : ∀ mark own i v, again mark own i v = decide (v < own)) :
    let d := m.compact now keeps place back boundary next
    CollectedLayers stays place m.bar 0 (got 0) m.toState.view d.toState.view
      (layersOf takes m.heap.log m.heap.log.length m.live m.own)
      (layersOf again d.heap.log d.heap.log.length d.live d.own) := by
  intro d
  have nested' : d.Nested := nested.compact places
  refine enough.covers.collected (upTo := upTo) (fun j v h => ⟨enough.stay j v h, enough.first j v h⟩)
    rfl (fun _ => rfl) (fun j v h => ?_) (Nat.zero_le _)
    (bounds_layersOf nested'.length (Nat.zero_le _) nested'.own) ?_ fun j l l' at_j at_j' => ?_
  · show (now (back (place v))).map _ = _
    rw [places.inverse v (enough.stay j v h), enough.content j v h]
  · rw [← List.length_map (f := Layer.own), own_layersOf nested.length,
      ← List.length_map (f := Layer.own), own_layersOf nested'.length]
    exact (List.length_map _).symm
  · have back := fun v reached => enough.given_back nested places low again_eq (Ref.move place) rfl
      (v := v) reached at_j at_j'
    have low := low_layersOf low l (List.mem_of_getElem? at_j)
    have low' := low_layersOf (bar := 0) (fun mark own i v taken => Nat.lt_of_lt_of_le
      (of_decide_eq_true ((again_eq mark own i v).symm.trans taken)) (Nat.le_max_left ..)) l'
        (List.mem_of_getElem? at_j')
    obtain ⟨_, e, own, _, at_e, at_own, rfl⟩ := layersOf_getElem? at_j
    obtain ⟨_, e', own', _, at_e', at_own', rfl⟩ := layersOf_getElem? at_j'
    have at_e' : (m.live.map (Choice.compact m.heap.log keeps place))[j]? = some e' := at_e'
    have at_own' : (m.own.map fun b => boundary (max b m.bar))[j]? = some own' := at_own'
    rw [List.getElem?_map, at_e] at at_e'
    rw [List.getElem?_map, at_own] at at_own'
    cases at_e'
    cases at_own'
    refine ⟨rfl, fun v stay => ?_, back, low, low'⟩
    rw [show max (layerOf again _ _ _ _).own 0 = _ from Nat.max_zero _]
    exact places.level v stay _

/-! ### What is needed, and no more -/

/-- **The record at the position `i` is needed.** It belongs to an alternative, `takes` selects it at
the retry of this one, and a newer reader can get at its variable. And it is the oldest such record
of its variable. -/
def Machine.Needed (m : Machine F) (takes : ℕ → ℕ → ℕ → ℕ → Bool) (got : ℕ → ℕ → Prop) (i : ℕ) :
    Prop :=
  ∃ j e own record, Belongs m.live m.own i j e own ∧ m.heap.log[i]? = some record ∧
    takes e.mark own i record.1 = true ∧ (∃ k ≤ j, got k record.1) ∧
    ∀ i' < i, e.mark ≤ i' → ∀ older, m.heap.log[i']? = some older → older.1 = record.1 →
      takes e.mark own i' record.1 = false

open Classical in
/-- **What is needed, and no more**: the contents of the variables that some reader can get at, and
the records that are needed. -/
theorem Machine.exists_suffices (m : Machine F) (takes : ℕ → ℕ → ℕ → ℕ → Bool) :
    let got := Gets m.bar m.toState.view (layersOf takes m.heap.log m.heap.log.length m.live m.own)
    ∃ (upTo : ℕ → ℕ) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool),
      m.Suffices takes (fun v => ∃ j, got j v) got upTo now keeps ∧
      (∀ j v, got j v → got (upTo v) v) ∧ ∀ i, keeps i = true ↔ m.Needed takes got i := by
  intro got
  let upTo : ℕ → ℕ := fun v => if some : ∃ j, got j v then Nat.find some else 0
  have least : ∀ j v, got j v → upTo v ≤ j ∧ got (upTo v) v := fun j v h => by
    have some : ∃ j, got j v := ⟨j, h⟩
    simp only [upTo, dite_eq_left some]
    exact ⟨Nat.find_min' some h, Nat.find_spec some⟩
  refine ⟨upTo, fun v => (m.toState.view.reader m.bar _ (upTo v)).store v,
    fun i => decide (m.Needed takes got i),
    ⟨Gets.covers .., fun j v h => ⟨j, h⟩, fun j v h => (least j v h).1, fun _ _ _ => rfl, ?_, ?_⟩,
    fun j v h => (least j v h).2, fun _ => decide_eq_true_iff⟩
  · intro i j e own record belongs at_i keep
    obtain ⟨j', e', own', record', belongs', at_i', taken, ⟨k, le, h⟩, _⟩ := of_decide_eq_true keep
    obtain ⟨rfl, rfl, rfl⟩ := belongs.unique belongs'
    obtain rfl := Option.some.inj (at_i.symm.trans at_i')
    exact ⟨⟨k, h⟩, (least k _ h).1.trans le, taken⟩
  · intro i j e own record belongs at_i ⟨k, h⟩ le taken first
    exact decide_eq_true ⟨j, e, own, record, belongs, at_i, taken, ⟨_, le, (least k _ h).2⟩, first⟩

open Classical in
/-- If all that a reader can get at is allocated, then finitely many variables stay. Each has what
the newest reader finds in it that can get at it. -/
theorem Machine.Nested.exists_retained (nested : m.Nested) (takes : ℕ → ℕ → ℕ → ℕ → Bool)
    (allocated : let layers := layersOf takes m.heap.log m.heap.log.length m.live m.own
      ∀ j v, Gets m.bar m.toState.view layers j v → v < (m.toState.view.reader m.bar layers j).next) :
    let got := Gets m.bar m.toState.view (layersOf takes m.heap.log m.heap.log.length m.live m.own)
    ∃ (retained : Finset ℕ) (upTo : ℕ → ℕ) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool),
      m.Suffices takes (· ∈ retained) got upTo now keeps ∧ (∀ j v, got j v → got (upTo v) v) ∧
      (∀ v, v ∈ retained ↔ ∃ j, got j v) ∧ ∀ i, keeps i = true ↔ m.Needed takes got i := by
  intro got
  obtain ⟨upTo, now, keeps, enough, newest, which⟩ := m.exists_suffices takes
  have lower := View.reader_next_le (c := m.toState.view) (bounds_layersOf (takes := takes)
    (log := m.heap.log) (top := m.heap.log.length) nested.length nested.bar nested.own)
  have stay : ∀ v, v ∈ (Finset.range m.next).filter (fun v => ∃ j, got j v) ↔ ∃ j, got j v := fun v =>
    Finset.mem_filter.trans ⟨And.right, fun ⟨j, h⟩ =>
      ⟨Finset.mem_range.2 (Nat.lt_of_lt_of_le (allocated j v h) (lower j)), j, h⟩⟩
  have same := funext fun v => propext (stay v).symm
  exact ⟨_, upTo, now, keeps, same ▸ enough, newest, stay, which⟩

/-- **To collect the machine that drops records in this way changes nothing for the readers.** -/
theorem Machine.Nested.collected (nested : m.Nested)
    (enough : m.Suffices (takesBelow true m.bar) stays got upTo now keeps)
    (places : Places stays place back boundary m.next next) :
    (m.layered true).Collected ((m.compact now keeps place back boundary next).layered true) stays
      (got 0) place :=
  ⟨fun _ _ => places.order,
    fun v stay lt => Nat.lt_of_lt_of_le ((places.level v stay _).1 lt) places.room,
    enough.collected nested places (fun _ _ _ _ => of_decide_eq_true) fun _ own _ v =>
      congrArg (fun n => decide (v < n)) (Nat.max_zero own), rfl, rfl⟩

/-- **It can be collected in every state in which all that a reader can get at is allocated**, so
that only what is needed stays. Then each record serves an alternative. -/
theorem Machine.Nested.exists_compact (nested : m.Nested) (allocated : (m.layered true).Allocated) :
    let got := (m.layered true).InReach
    ∃ (retained : Finset ℕ) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool),
      let d := m.compact now keeps (rank retained) (unrank retained) (rank retained) retained.card
      (m.layered true).Collected (d.layered true) (· ∈ retained) (got 0) (rank retained) ∧
      d.Nested ∧ d.RecordsServe ∧ (∀ v, v ∈ retained ↔ ∃ j, got j v) ∧
      ∀ i, keeps i = true ↔ m.Needed (takesBelow true m.bar) got i := by
  intro got
  obtain ⟨retained, upTo, now, keeps, enough, _, stay, which⟩ := nested.exists_retained _ allocated
  have places := places_rank retained m.next
  refine ⟨retained, now, keeps, nested.collected enough places, nested.compact places,
    fun n moved at_n => ?_, stay, which⟩
  obtain ⟨record, chosen, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans at_n)
  obtain ⟨i, at_i, keep, rfl⟩ := getElem?_selected chosen
  obtain ⟨j, e, own, _, belongs, at_i', taken, ⟨k, _, h⟩, _⟩ := (which i).1 keep
  obtain rfl := Option.some.inj (at_i.symm.trans at_i')
  refine ⟨(e.compact m.heap.log keeps (rank retained), rank retained (max own m.bar)),
    List.mem_of_getElem? (i := j) (List.getElem?_zip_eq_some.2
      ⟨(List.getElem?_map ..).trans (congrArg (Option.map _) belongs.which),
        (List.getElem?_map ..).trans (congrArg (Option.map _) belongs.number)⟩), ?_, ?_⟩
  · show (compactLog _ keeps _ 0 (m.heap.log.take e.mark)).length ≤ _
    rw [compactLog, List.length_map]
    exact length_selected_take_mono _ _ belongs.above
  · exact Nat.lt_of_lt_of_le ((places.level _ ((stay _).2 ⟨k, h⟩) _).1 (of_decide_eq_true taken))
      (Nat.le_max_left ..)

/-- What a reader finds in a variable it holds now, or it stands in a record. And the registers and
the kept values that the reader finds are there. -/
theorem View.reader_origin {log : Log F} {bar : ℕ} {r : Ref F} :
    ∀ {c : View F} {top : ℕ} {live : List (Choice F)} {owns : List ℕ} (j : ℕ),
    let d := c.reader bar (layersOf takes log top live owns) j
    d.kept = c.kept ∧ (d.regs = c.regs ∨ ∃ e ∈ live, d.regs = e.regs) ∧
      ∀ v, d.store v = some r → c.store v = some r ∨ ∃ record ∈ log, record.1 = v ∧
        record.2 = some r
  | _, _, [], _, _ | _, _, _ :: _, [], _ | _, _, _ :: _, _ :: _, 0 =>
    ⟨rfl, .inl rfl, fun _ => .inl⟩
  | c, top, e :: live, own :: owns, j + 1 => by
    obtain ⟨kept, regs, store⟩ := View.reader_origin (r := r)
      (c := c.returned (layerOf takes log top e own) (max own bar)) (top := e.mark) (live := live)
      (owns := owns) j
    refine ⟨kept, .inr (regs.elim (fun same => ⟨e, .head _, same⟩)
      fun ⟨e', mem, same⟩ => ⟨e', .tail _ mem, same⟩), fun v found => (store v found).elim ?_ .inr⟩
    show ((layerOf takes log top e own).back v).getD (c.store v) = some r → _
    cases old : (layerOf takes log top e own).back v with
    | none => exact .inl
    | some s =>
      rintro rfl
      obtain ⟨n, at_n, _⟩ := mem_selected.1 (List.of_mem_dlookup (Option.mem_def.2 old))
      exact .inr ⟨⟨v, some r⟩, List.mem_of_getElem? (getElem?_between.1 at_n).1, rfl, rfl⟩

/-- **A collector may mark once**, from all registers and kept values through the contents of the
store and through the old contents in the log (`Marked`). Then each variable that is marked keeps
what it holds. Of the records of marked variables that a retry takes back the oldest stay, of each
variable and for each alternative. -/
theorem Machine.Suffices.of_marked {stays : ℕ → Bool} (marked : Marked m.toState stays)
    (taken : ∀ i j e own record, Belongs m.live m.own i j e own → m.heap.log[i]? = some record →
      keeps i = true → stays record.1 = true ∧ takes e.mark own i record.1 = true)
    (oldest : ∀ i j e own record, Belongs m.live m.own i j e own → m.heap.log[i]? = some record →
      stays record.1 = true → takes e.mark own i record.1 = true →
      (∀ i' < i, e.mark ≤ i' → ∀ older, m.heap.log[i']? = some older → older.1 = record.1 →
        takes e.mark own i' record.1 = false) → keeps i = true) :
    m.Suffices takes (stays · = true) (fun _ v => stays v = true) (fun _ => 0) m.heap.store keeps where
  covers := by
    refine ⟨fun j _ => ?_, fun _ _ _ _ stay _ => stay⟩
    have origin := fun r => View.reader_origin (takes := takes) (log := m.heap.log) (bar := m.bar)
      (r := r) (c := m.toState.view) (top := m.heap.log.length) (live := m.live) (owns := m.own) j
    refine ⟨fun r mem => ?_, fun k r found => ?_, fun v r stay _ found => ?_⟩
    · rcases (origin r).2.1 with same | ⟨e, live, same⟩
      · rw [same] at mem
        exact marked.regs r mem
      · rw [same] at mem
        exact marked.live e live r mem
    · exact marked.kept k r ((congrFun (origin r).1 k).symm.trans found)
    · rcases (origin r).2.2 v found with found | ⟨record, mem, rfl, old⟩
      · exact marked.store v r stay found
      · exact marked.log record mem stay r old
  stay _ _ := id
  first _ _ _ := Nat.zero_le _
  content _ v _ :=
    congrArg (fun c : View F => c.store v) (View.reader_zero m.bar m.toState.view _).symm
  taken i j e own record belongs at_i keep :=
    have ⟨stay, taken⟩ := taken i j e own record belongs at_i keep
    ⟨stay, Nat.zero_le _, taken⟩
  oldest i j e own record belongs at_i some _ := oldest i j e own record belongs at_i
    (some.elim fun _ => id)

end Collector

/-! ## The collector of a machine that decides at the retry -/

section Late

variable {m : Late F} {stays : ℕ → Prop} {got : ℕ → ℕ → Prop} {upTo : ℕ → ℕ}
  {now : ℕ → Option (Ref F)} {keeps : ℕ → Bool} {place back boundary : ℕ → ℕ} {next : ℕ}

/-- What the notes bring back lies below the bound of the alternative. -/
theorem Late.Noted.takenBack_low (noted : m.Noted) (mark own i v : ℕ)
    (taken : takenBack m.notes mark own i v = true) : v < max own m.bar := by
  rcases takenBack_iff.1 taken with lt | ⟨n, at_n, _, _, lt⟩
  · exact Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)
  · exact Nat.lt_of_lt_of_le lt ((noted.low n at_n).2.trans (Nat.le_max_right ..))

/-- After a collection the machine needs no notes. -/
theorem Late.Noted.compacted (noted : m.Noted)
    (places : Places stays place back boundary m.next next) :
    (m.compact now keeps place back boundary next).Noted :=
  ⟨noted.toNested.compact places, nofun, fun _ _ => .inl (Nat.zero_le _), nofun,
    List.pairwise_of_forall fun _ _ => .inl ((Nat.min_le_right ..).trans (Nat.zero_le _))⟩

/-- **To collect in this way changes nothing for the readers**, and the machine can go on without its
notes. -/
theorem Late.Noted.compact (noted : m.Noted)
    (enough : m.toMachine.Suffices (takenBack m.notes) stays got upTo now keeps)
    (places : Places stays place back boundary m.next next) :
    m.layered.Collected (m.compact now keeps place back boundary next).layered stays (got 0) place ∧
      (m.compact now keeps place back boundary next).Noted :=
  ⟨⟨fun _ _ => places.order,
      fun v stay lt => Nat.lt_of_lt_of_le ((places.level v stay _).1 lt) places.room,
      enough.collected noted.toNested places noted.takenBack_low fun _ _ _ _ => Bool.or_false _,
      rfl, rfl⟩, noted.compacted places⟩

/-- **It can be collected in every state in which all that a reader can get at is allocated**, so
that only what is needed stays, on the first places and in the old order. -/
theorem Late.Noted.exists_compact (noted : m.Noted) (allocated : m.layered.Allocated) :
    let got := m.layered.InReach
    ∃ (retained : Finset ℕ) (now : ℕ → Option (Ref F)) (keeps : ℕ → Bool),
      let d := m.compact now keeps (rank retained) (unrank retained) (rank retained) retained.card
      m.layered.Collected d.layered (· ∈ retained) (got 0) (rank retained) ∧ d.Noted ∧
      (∀ v, v ∈ retained ↔ ∃ j, got j v) ∧
      ∀ i, keeps i = true ↔ m.Needed (takenBack m.notes) got i := by
  intro got
  obtain ⟨retained, _, now, keeps, enough, _, stay, which⟩ :=
    noted.toNested.exists_retained _ allocated
  obtain ⟨collected, noted⟩ := noted.compact enough (places_rank retained m.next)
  exact ⟨retained, now, keeps, collected, noted, stay, which⟩

/-! ### The freedom at the retry -/

/-- **A retry that undoes every record from the place `P` on**, besides those that it takes back in
any case, and that puts the frontier back only as far as `f`. Of its notes the machine keeps those
that stand no higher than the mark and whose number is no higher than `f`. At the mark it notes the
bar, or `f` if this is lower. -/
def Late.retryFrom (m : Late F) (P f : ℕ) : Late F := match m.live, m.own with
  | e :: older, own :: owns =>
    { m with
      next := f
      heap := undoneTo (fun i v => decide (P ≤ i) || takenBack m.notes e.mark own i v) e.mark m.heap
      regs := e.regs
      live := older
      own := owns
      bar := min m.bar f
      notes := (e.mark, min m.bar f) ::
        m.notes.filter fun n => decide (n.1 ≤ e.mark ∧ n.2 ≤ f) }
  | _, _ => m

/-- Of what lies below `f` it takes back what the retry takes back in any case. -/
theorem takenBack_from {notes : List (ℕ × ℕ)} {mark own P f i v : ℕ}
    (since : f = own ∨ ∃ n ∈ notes, mark ≤ n.1 ∧ n.1 ≤ P ∧ f ≤ n.2) (lt : v < f) :
    (decide (P ≤ i) || takenBack notes mark own i v) = takenBack notes mark own i v := by
  cases reached : decide (P ≤ i) with
  | false => rfl
  | true =>
    exact (takenBack_iff.2 (since.imp lt.trans_eq fun ⟨n, at_n, above, under, high⟩ =>
      ⟨n, at_n, above, under.trans (of_decide_eq_true reached), lt.trans_le high⟩)).symm

/-- A note that is too high to be kept stands at the mark, and the new one says what it says. -/
theorem Late.Noted.at_mark (noted : m.Noted) {p : Choice F × ℕ} (mem : p ∈ m.live.zip m.own) {f : ℕ}
    (own_le : p.2 ≤ f) {n : ℕ × ℕ} (at_n : n ∈ m.notes) (le : n.1 ≤ p.1.mark) (lt : f < n.2) :
    n.1 = p.1.mark :=
  Nat.le_antisymm le (Nat.le_of_not_lt fun less =>
    Nat.not_le.2 lt ((noted.below n at_n p mem less).trans own_le))

/-- The notes that are kept take back the same below `f`. -/
theorem Late.Noted.takenBack_kept (noted : m.Noted) {p : Choice F × ℕ} (mem : p ∈ m.live.zip m.own)
    {f : ℕ} (own_le : p.2 ≤ f) {mark own i v : ℕ} (lt : v < f) :
    takenBack ((p.1.mark, min m.bar f) :: m.notes.filter fun n =>
        decide (n.1 ≤ p.1.mark ∧ n.2 ≤ f)) mark own i v =
      takenBack ((p.1.mark, m.bar) :: m.notes.filter fun n => decide (n.1 ≤ p.1.mark))
        mark own i v := by
  refine Bool.eq_iff_iff.2 (takenBack_iff.trans (Iff.trans (or_congr_right ⟨?_, ?_⟩)
    takenBack_iff.symm))
  · rintro ⟨n, at_n, above, under, low⟩
    rcases List.mem_cons.1 at_n with rfl | at_n
    · exact ⟨_, .head _, above, under, Nat.lt_of_lt_of_le low (Nat.min_le_left ..)⟩
    · obtain ⟨at_n, both⟩ := List.mem_filter.1 at_n
      exact ⟨n, .tail _ (List.mem_filter.2 ⟨at_n, decide_eq_true (of_decide_eq_true both).1⟩),
        above, under, low⟩
  · rintro ⟨n, at_n, above, under, low⟩
    rcases List.mem_cons.1 at_n with rfl | at_n
    · exact ⟨_, .head _, above, under, Nat.lt_min.2 ⟨low, lt⟩⟩
    · obtain ⟨at_n, le⟩ := List.mem_filter.1 at_n
      have le := of_decide_eq_true le
      rcases Nat.lt_or_ge f n.2 with more | less
      · have eq := noted.at_mark mem own_le at_n le more
        exact ⟨_, .head _, eq ▸ above, eq ▸ under,
          Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le low (noted.low n at_n).2, lt⟩⟩
      · exact ⟨n, .tail _ (List.mem_filter.2 ⟨at_n, decide_eq_true ⟨le, less⟩⟩), above, under, low⟩

/-- **The freedom at the retry.** The retry may put the frontier back to the number of the
alternative, and then undo every record from any place `P` on. Or it may put it back to `f`, if there
is a note since the save that stands no higher than `P` and whose number is no lower than `f`. A store
for good leaves such a note, with its place in the log for `P` and the frontier there for `f`. In both
cases nothing that can still be got at may lie at or above the new frontier. -/
theorem Late.Noted.retryFrom (noted : m.Noted) {e : Choice F} {older : List (Choice F)} {own : ℕ}
    {owns : List ℕ} (live : m.live = e :: older) (numbers : m.own = own :: owns) {P f : ℕ}
    (own_le : own ≤ f) (since : f = own ∨ ∃ n ∈ m.notes, e.mark ≤ n.1 ∧ n.1 ≤ P ∧ f ≤ n.2)
    (below : ∀ j v, (m.step .retry).layered.InReach j v → v < f) :
    (m.step .retry).layered.Collected (m.retryFrom P f).layered (· < f)
        ((m.step .retry).layered.InReach 0) id ∧
      (m.retryFrom P f).Noted := by
  have after := noted.step .retry
  obtain ⟨⟨⟨next, ⟨store, log⟩, regs, kept, alternatives, location⟩, all, bar, rule⟩, notes⟩ := m
  obtain rfl : alternatives = e :: older := live
  obtain rfl : all = own :: owns := numbers
  obtain ⟨inside, marks⟩ := List.pairwise_cons.1 noted.marks
  have le : e.mark ≤ log.length := inside _ (.head _)
  have length : (log.take e.mark).length = e.mark := List.length_take.trans (Nat.min_eq_left le)
  have lower : ∀ p ∈ older.zip owns, p.1.mark ≤ e.mark := fun p mem =>
    (List.pairwise_cons.1 marks).1 _
      (List.mem_map_of_mem (List.of_mem_zip (a := p.1) (b := p.2) mem).1)
  have noted' : (Late.retryFrom ⟨⟨⟨next, ⟨store, log⟩, regs, kept, e :: older, location⟩, own :: owns,
      bar, rule⟩, notes⟩ P f).Noted := by
    obtain ⟨first, sorted⟩ := List.pairwise_cons.1 (List.pairwise_cons.1 noted.own).2
    refine ⟨⟨Nat.succ.inj noted.length, List.pairwise_cons.2 ⟨fun b mem => (first b mem).trans own_le,
      sorted⟩, Nat.min_le_right .., after.marks⟩, List.forall_mem_cons.2
        ⟨⟨Nat.le_of_eq length.symm, Nat.le_refl _⟩, fun n mem => ?_⟩,
      fun p mem => .inr ⟨_, .head _, lower p mem, Nat.le_refl _⟩, List.forall_mem_cons.2
        ⟨fun p mem lt => absurd (lower p mem) (Nat.not_le.2 lt), fun n mem p mem' =>
          noted.below n (List.mem_filter.1 mem).1 p (.tail _ mem')⟩, ?_⟩
    · obtain ⟨mem, both⟩ := List.mem_filter.1 mem
      obtain ⟨le, le'⟩ := of_decide_eq_true both
      exact ⟨le.trans (Nat.le_of_eq length.symm), Nat.le_min.2 ⟨(noted.low n mem).2, le'⟩⟩
    · refine (List.pairwise_cons.1 noted.between).2.imp_of_mem fun {q p} mem _ between => ?_
      rcases between with le | ⟨n, at_n, le₁, le₂, le₃⟩
      · exact .inl ((min_le_min_left _ (Nat.min_le_left ..)).trans le)
      · refine .inr ?_
        rcases Nat.lt_or_ge f n.2 with more | less
        · have eq := noted.at_mark (.head _) own_le at_n (le₂.trans (lower q mem)) more
          exact ⟨_, .head _, eq ▸ le₁, eq ▸ le₂, Nat.min_le_right ..⟩
        · exact ⟨n, .tail _ (List.mem_filter.2
            ⟨at_n, decide_eq_true ⟨le₂.trans (lower q mem), less⟩⟩), le₁, le₂,
            (min_le_min_left _ (Nat.min_le_left ..)).trans le₃⟩
  have move_id : (Ref.move id : Ref F → Ref F) = id := funext Ref.move_id
  refine ⟨⟨fun _ _ _ _ lt => lt, fun _ lt _ => lt, ?_, rfl, rfl⟩, noted'⟩
  refine (Gets.covers bar _ _).collected (upTo := fun _ => 0)
    (fun j v h => ⟨below j v h, Nat.zero_le _⟩) (by rw [move_id, List.map_id]; rfl)
    (fun k => by rw [move_id, Option.map_id]; rfl) (fun j v h => ?_) (Nat.min_le_right ..)
    (bounds_layersOf noted'.length noted'.bar noted'.own) ?_ fun j l l' at_j at_j' => ?_
  · rw [View.reader_zero, move_id, Option.map_id]
    refine (undone_eq _ store v).trans (Eq.trans (congrArg (Option.getD · _) ?_)
      (undone_eq _ store v).symm)
    exact dlookup_selected_congr fun n => takenBack_from since (below j v h)
  · rw [← List.length_map (f := Layer.own), ← List.length_map (f := Layer.own)]
    exact congrArg List.length ((own_layersOf after.length).trans (own_layersOf noted'.length).symm)
  · have low := low_layersOf after.takenBack_low l (List.mem_of_getElem? at_j)
    have low' := low_layersOf noted'.takenBack_low l' (List.mem_of_getElem? at_j')
    obtain ⟨t, a, b, at_t, at_a, at_b, rfl⟩ := layersOf_getElem? at_j
    obtain ⟨t', a', b', at_t', at_a', at_b', rfl⟩ := layersOf_getElem? at_j'
    obtain rfl := Option.some.inj (at_t.symm.trans at_t')
    obtain rfl := Option.some.inj (at_a.symm.trans at_a')
    obtain rfl := Option.some.inj (at_b.symm.trans at_b')
    refine ⟨by rw [move_id, List.map_id]; rfl, fun v (lt : v < f) => ?_, fun v ⟨k, h⟩ => ?_, low, low'⟩
    · show v < max b bar ↔ v < max b (min bar f)
      omega
    · rw [ite_eq_left (Nat.zero_le j), move_id, Option.map_id_fun, Option.map_id]
      exact dlookup_selected_congr fun n => noted.takenBack_kept (.head _) own_le (below k v h)

end Late

/-! ## Runs with collections -/

/-- **A run of the machine that decides at the retry, with collections.** With the program `ops`
still to run, `m` gives the outputs `out` and comes to `n` with `rest` still to run. Between two
operations it may forget registers that the rest of the program never mentions, it may be collected
(`Late.Noted.compact`), and the frontier may go up. -/
inductive Late.Run : Late F → List (Op F) → List (Out F) → Late F → List (Op F) → Prop
  | done {m : Late F} {rest : List (Op F)} : Run m rest [] m rest
  | step {m n : Late F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      Run (m.step op) ops out n rest →
      Run m (op :: ops) ((AssignableArguments.step m.toState op).2 :: out) n rest
  | forget {m n : Late F} {c' : State F} {gone : Gone} {ops rest : List (Op F)}
      {out : List (Out F)} : Spares gone ops → Forgotten gone m.toState c' →
      Run {m with toState := c'} ops out n rest → Run m ops out n rest
  | collect {m m' n : Late F} {stays reached : ℕ → Prop} {place : ℕ → ℕ} {ops rest : List (Op F)}
      {out : List (Out F)} : m.layered.Collected m'.layered stays reached place → m'.Noted →
      Run m' ops out n rest → Run m ops out n rest
  | higher {m n : Late F} {next : ℕ} {ops rest : List (Op F)} {out : List (Out F)} :
      m.next ≤ next → Run {m with next := next} ops out n rest → Run m ops out n rest

/-- **A run of the machine that drops records**, with collections. It need not drop them at once: when
the bar goes up, each record has to serve an alternative. -/
inductive Machine.Swept :
    Machine F → List (Op F) → List (Out F) → Machine F → List (Op F) → Prop
  | done {m : Machine F} {rest : List (Op F)} : Swept m rest [] m rest
  | step {m n : Machine F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      (m.raises op = true → m.RecordsServe) → Swept (m.step op) ops out n rest →
      Swept m (op :: ops) ((AssignableArguments.step m.toState op).2 :: out) n rest
  | forget {m n : Machine F} {c' : State F} {gone : Gone} {ops rest : List (Op F)}
      {out : List (Out F)} : Spares gone ops → Forgotten gone m.toState c' →
      Swept {m with toState := c'} ops out n rest → Swept m ops out n rest
  | collect {m m' n : Machine F} {stays reached : ℕ → Prop} {place : ℕ → ℕ} {ops rest : List (Op F)}
      {out : List (Out F)} : (m.layered true).Collected (m'.layered true) stays reached place →
      m'.Nested → Swept m' ops out n rest → Swept m ops out n rest
  | higher {m n : Machine F} {next : ℕ} {ops rest : List (Op F)} {out : List (Out F)} :
      m.next ≤ next → Swept {m with next := next} ops out n rest → Swept m ops out n rest

section Runs

variable {ops rest : List (Op F)} {out : List (Out F)}

theorem Machine.Nested.higher {m : Machine F} (nested : m.Nested) {next : ℕ} (le : m.next ≤ next) :
    Machine.Nested {m with next := next} :=
  ⟨nested.length, List.pairwise_cons.2 ⟨fun _ mem => (nested.own_le mem).trans le,
    (List.pairwise_cons.1 nested.own).2⟩, nested.bar.trans le, nested.marks⟩

/-- **The notes go by the numbers, by the marks and by the length of the log**, and by nothing else.
The frontier may be higher. -/
theorem Late.Noted.of_same {F' : Type u} {m : Late F} {n : Late F'} (noted : m.Noted)
    (next : m.next ≤ n.next) (own : n.own = m.own) (bar : n.bar = m.bar) (notes : n.notes = m.notes)
    (log : n.heap.log.length = m.heap.log.length)
    (marks : n.live.map Choice.mark = m.live.map Choice.mark) : n.Noted := by
  have zip : (n.live.zip n.own).map (Prod.map Choice.mark id) =
      (m.live.zip m.own).map (Prod.map Choice.mark id) := by
    rw [← List.zip_map_left, ← List.zip_map_left, marks, own]
  have each (P : ℕ × ℕ → Prop) (all : ∀ p ∈ m.live.zip m.own, P (p.1.mark, p.2)) :
      ∀ p ∈ n.live.zip n.own, P (p.1.mark, p.2) :=
    (List.forall_mem_map (P := P)).1 (zip ▸ List.forall_mem_map.2 all)
  have pairs (R : ℕ × ℕ → ℕ × ℕ → Prop)
      (all : (m.live.zip m.own).Pairwise fun q p => R (q.1.mark, q.2) (p.1.mark, p.2)) :
      (n.live.zip n.own).Pairwise fun q p => R (q.1.mark, q.2) (p.1.mark, p.2) :=
    (List.pairwise_map (R := R)).1 (zip ▸ List.pairwise_map.2 all)
  have length := congrArg List.length marks
  rw [List.length_map, List.length_map] at length
  obtain ⟨⟨length', own', bar', marks'⟩, low, raised, below, between⟩ := noted
  rw [← own, ← bar] at *
  rw [← notes, ← log] at *
  obtain ⟨first, rest⟩ := List.pairwise_cons.1 own'
  exact ⟨⟨length'.trans length.symm, List.pairwise_cons.2 ⟨fun _ mem => (first _ mem).trans next,
      rest⟩, bar'.trans next, marks ▸ marks'⟩, low,
    each (fun p => n.bar ≤ p.2 ∨ ∃ k ∈ n.notes, p.1 ≤ k.1 ∧ n.bar ≤ k.2) raised,
    fun k mem => each (fun p => k.1 < p.1 → k.2 ≤ p.2) (below k mem),
    pairs (fun q p => min q.2 n.bar ≤ p.2 ∨
      ∃ k ∈ n.notes, p.1 ≤ k.1 ∧ k.1 ≤ q.1 ∧ min q.2 n.bar ≤ k.2) between⟩

theorem Late.Noted.higher {m : Late F} (noted : m.Noted) {next : ℕ} (le : m.next ≤ next) :
    Late.Noted {m with next := next} := noted.of_same le rfl rfl rfl rfl rfl

/-- Without a collection. -/
theorem Late.Run.of_run (m : Late F) (ops rest : List (Op F)) :
    m.Run (ops ++ rest) (m.outs ops) (m.after ops) rest := by
  induction ops generalizing m with
  | nil => exact .done
  | cons op ops ih => exact .step (ih (m.step op))

theorem Late.Run.trans {m k n : Late F} {last : List (Op F)} {out' : List (Out F)}
    (first : m.Run ops out k rest) (second : k.Run rest out' n last) :
    m.Run ops (out ++ out') n last := by
  induction first with
  | done => exact second
  | step _ ih => exact .step (ih second)
  | forget spares forgotten _ ih => exact .forget spares forgotten (ih second)
  | collect collected noted _ ih => exact .collect collected noted (ih second)
  | higher le _ ih => exact .higher le (ih second)

/-- **The machine may forget registers.** -/
theorem Late.Noted.forgotten {m : Late F} (noted : m.Noted) {gone : Gone} {c' : State F}
    (forgotten : Forgotten gone m.toState c') : Late.Noted {m with toState := c'} := by
  obtain ⟨⟨c, own, bar, rule⟩, notes⟩ := m
  cases forgotten with | intro _ later =>
  exact noted.of_same (Nat.le_refl _) rfl rfl rfl rfl later.marks

theorem Late.Noted.layered_forgotten {m : Late F} (noted : m.Noted) {gone : Gone} {c' : State F}
    (forgotten : Forgotten gone m.toState c') :
    m.layered.Forgotten gone (Late.layered {m with toState := c'}) := by
  have length := noted.length
  obtain ⟨⟨c, own, bar, rule⟩, notes⟩ := m
  cases forgotten with | intro regs later => exact .intro regs (later.layers _ _ _ length)

theorem Machine.Nested.layered_forgotten {m : Machine F} (nested : m.Nested) {gone : Gone}
    {c' : State F} (forgotten : Forgotten gone m.toState c') :
    (m.layered true).Forgotten gone (Machine.layered {m with toState := c'} true) := by
  have length := nested.length
  obtain ⟨c, own, bar, rule⟩ := m
  cases forgotten with | intro regs later => exact .intro regs (later.layers _ _ _ length)

theorem Late.Run.layered {m n : Late F} (run : m.Run ops out n rest) (noted : m.Noted) :
    m.layered.Run ops out n.layered rest ∧ n.Noted := by
  induction run with
  | done => exact ⟨.done, noted⟩
  | @step m n op ops rest out _ ih =>
    obtain ⟨same, step⟩ := Late.layered_step noted op
    obtain ⟨run, last⟩ := ih (noted.step op)
    exact ⟨same ▸ .step (step ▸ run), last⟩
  | forget spares forgotten _ ih =>
    exact (ih (noted.forgotten forgotten)).imp_left (.forget spares (noted.layered_forgotten forgotten))
  | collect collected noted' _ ih => exact (ih noted').imp_left (.collect collected)
  | higher le _ ih => exact (ih (noted.higher le)).imp_left (.skip le fun _ _ => rfl)

theorem Machine.Swept.layered {m n : Machine F} (run : m.Swept ops out n rest) (nested : m.Nested) :
    (m.layered true).Run ops out (n.layered true) rest ∧ n.Nested := by
  induction run with
  | done => exact ⟨.done, nested⟩
  | @step m n op ops rest out serve _ ih =>
    obtain ⟨same, step, store⟩ := Machine.layered_step_below nested (tidy := true) op fun _ => serve
    obtain ⟨run, last⟩ := ih (nested.step op)
    have next : ((m.layered true).step op).next = (m.step op).next :=
      congrArg (fun l : Layered F => l.next) step
    refine ⟨same ▸ .step (.skip (Nat.le_refl _) (σ := (m.step op).heap.store)
      (fun v lt => store v (.inl (next ▸ lt))) ?_), last⟩
    exact step ▸ run
  | forget spares forgotten _ ih =>
    exact (ih (nested.forgotten forgotten)).imp_left
      (.forget spares (nested.layered_forgotten forgotten))
  | collect collected nested' _ ih => exact (ih nested').imp_left (.collect collected)
  | higher le _ ih => exact (ih (nested.higher le)).imp_left (.skip le fun _ _ => rfl)

theorem Late.Noted.renumbered {m : Late F} (noted : m.Noted) (allocated : m.layered.Allocated) :
    m.layered.Renumbered m.layered :=
  allocated.renumbered rfl noted.bar (bounds_layersOf noted.length noted.bar noted.own)
    (low_layersOf noted.takenBack_low)

theorem Machine.Nested.renumbered {m : Machine F} (nested : m.Nested)
    (allocated : (m.layered true).Allocated) : (m.layered true).Renumbered (m.layered true) :=
  allocated.renumbered rfl nested.bar (bounds_layersOf nested.length nested.bar nested.own)
    (low_layersOf fun _ _ _ _ => of_decide_eq_true)

/-- **What a run comes to, next to the machine that is never collected.** The operations that are done
gave the outputs of this machine, and the two differ then in the numbers alone, and in registers that
are never mentioned again. The run starts where the notes say enough, all that a reader can get at is
allocated, and following variables ends. -/
theorem Late.Run.renumbered {m n : Late F} (run : m.Run ops out n rest) (noted : m.Noted)
    (allocated : m.layered.Allocated) (ends : m.layered.Follows ops) :
    ∃ first, ops = first ++ rest ∧ out = m.outs first ∧ ∃ gone l₁, Spares gone rest ∧
      (m.after first).layered.Forgotten gone l₁ ∧ l₁.Renumbered n.layered ∧ l₁.Follows rest := by
  obtain ⟨first, split, outs, last⟩ :=
    (run.layered noted).1.renumbered (noted.renumbered allocated) ends
  rw [Late.layered_outs noted] at outs
  rw [Late.layered_after noted] at last
  exact ⟨first, split, outs, last⟩

/-- **A collection in the middle of a run is not noticed**, whatever the program stores for good. The
outputs so far, followed by those of the rest from the state that the run comes to, are those of the
machine that is never collected. And this state is again one that can be collected
(`Late.Noted.exists_compact`). -/
theorem Late.Run.outs_eq {m n : Late F} (run : m.Run ops out n rest) (noted : m.Noted)
    (allocated : m.layered.Allocated) (ends : m.layered.Follows ops) :
    out ++ n.outs rest = m.outs ops ∧ n.Noted ∧ n.layered.Allocated := by
  obtain ⟨_, _, _, _, _, _, _, like, _⟩ := run.renumbered noted allocated ends
  obtain ⟨run, last⟩ := run.layered noted
  rw [← Late.layered_outs last, ← Late.layered_outs noted]
  exact ⟨run.outs_eq (noted.renumbered allocated) ends, last, like.allocated⟩

/-- At the start nobody can get at anything. -/
theorem Late.allocated_empty (rule : Rule F) :
    (Late.layered ({rule := rule} : Late F)).Allocated :=
  (Layered.Renumbered.empty rule).allocated

/-- **The outputs of a program, however often it is collected on the way**: those of the machine that
drops each record as soon as it serves no alternative. Following variables has to end in this
machine. It does if the newer of two free variables refers to the older
(`late_follows_of_newerToOlder`). -/
theorem late_run_outs (rule : Rule F) {n : Late F} (run : Late.Run {rule := rule} ops out n rest)
    (ends : Layered.Follows {rule := rule} ops) :
    out ++ n.outs rest = Machine.tidiedOuts {rule := rule} ops ∧ n.Noted ∧ n.layered.Allocated :=
  (run.outs_eq .empty (Late.allocated_empty rule) ends).imp_left (·.trans (late_outs rule ops))

/-- **The same of the machine that drops records**, if at each store that raises the bar every record
serves an alternative. In between, and at a retry, others may still be there. -/
theorem Machine.Swept.outs_eq_tidied {m n : Machine F} (run : m.Swept ops out n rest)
    (nested : m.Nested) (allocated : (m.layered true).Allocated)
    (ends : (m.layered true).Follows ops) : out ++ n.tidiedOuts rest = m.tidiedOuts ops := by
  obtain ⟨run, last⟩ := run.layered nested
  rw [Machine.tidiedOuts_eq nested, Machine.tidiedOuts_eq last,
    run.outs_eq (nested.renumbered allocated) ends]

/-- There is such a run if following variables ends in a machine that differs from this one in the
numbers of the variables alone. -/
theorem Machine.Nested.exists_swept {l₀ : Layered F} {m : Machine F} (nested : m.Nested)
    (like : l₀.Renumbered (m.layered true)) (ends : l₀.Follows ops) :
    ∃ out n, m.Swept ops out n [] := by
  induction ops generalizing m l₀ with
  | nil => exact ⟨_, _, .done⟩
  | cons op ops ih =>
    obtain ⟨_, _, _, collected, nested', serve, _⟩ := nested.exists_compact like.allocated
    obtain ⟨_, n, run⟩ := ih (nested'.step op)
      ((Machine.layered_step nested' (tidy := true) (fun _ => serve) op).2 ▸
        ((like.collect collected).step ends.1 op).2) ends.2
    exact ⟨_, n, .collect collected nested' (.step (fun _ => serve) run)⟩

/-- **Every program has such a run**, for the machine can be collected before every operation. -/
theorem Machine.exists_swept (rule : Rule F) (ends : Layered.Follows {rule := rule} ops) :
    ∃ n, Machine.Swept {rule := rule} ops (Machine.tidiedOuts {rule := rule} ops) n [] := by
  have nested : Machine.Nested ({rule := rule} : Machine F) := Machine.Bounded.empty.toNested
  have allocated := Late.allocated_empty rule
  obtain ⟨out, n, run⟩ := nested.exists_swept (nested.renumbered allocated) ends
  have same := run.outs_eq_tidied nested allocated ends
  rw [Machine.tidiedOuts, List.append_nil] at same
  exact ⟨n, same ▸ run⟩

end Runs

end Mettapedia.Machines.AssignableArguments
