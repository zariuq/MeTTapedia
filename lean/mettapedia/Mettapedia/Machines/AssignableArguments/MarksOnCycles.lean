module

public import Mettapedia.Machines.AssignableArguments.ReadersAfter
public import Mettapedia.Machines.MarkedCycles

/-!
# Marks on the cycles that assignments make

An assignment can put a term into itself, and then a walk over it goes round for ever. The remedy is
a mark on some of the contents (`MarkedCycles`). This says which contents need one in the machine that
decides at the retry which changes it takes back (`Late`). The marks have to be enough for *every*
reader: for the computation now, and for each alternative when it is retried. The program may store
for good what it likes, and the machine may be collected on the way.

**The rule** (`Late.Marks`). An operation writes a term to a variable.

* The term gets a mark if it leads back to the variable, in the present store, through contents
  without a mark.
* If the write is for good and the term has a variable, it gets a mark also when some reader finds a
  content that is not the present one, in another variable that it can get at. The same term with
  another mark is another content.

* `Late.MarkedRun.safe`: **with these marks every cycle passes a mark, for every reader**, all through
  a run with collections. From the start this is `marked_run`. So all walks end
  (`marked_run_walks_end`). Every run of the machine has such marks (`Late.Run.exists_marked`).
* `Late.Safe.write_iff`: the exact condition for one write.
* **Simpler rules give more marks.** A machine may mark every term with a variable that it writes, and
  then it looks at nothing else (`Late.Marks.of_all`). It may do so for the writes for good only, and
  see for the others whether the term leads back (`Late.Marks.of_lasting`). Or it looks for the second
  part at the records of the open alternatives (`Late.Marks.of_records`). If no alternative is open,
  the first part is the whole rule (`Late.Marks.of_no_alternative`).

**A mark belongs to a content**, in the store and in the records. A retry brings back each content
with its mark (`Late.carry_keeps`), also when it uses its freedom (`Late.MarkedRun.retryFrom`). A
collector moves the content with its mark (`Late.MarkedRun.compact`,
`Late.Noted.exists_marked_compact`). Nothing else is asked of the collector, though it drops records
and gives some variables their old content early.

**What a reader finds** is what the retry of this machine gives back. A plain log would give back
more, and the rule for a plain log is not enough here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Relation (TransGen)
open Mettapedia.Machines.MarkedCycles (Marking Readers Heap not_leadsBack)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.CellHeapPacking (rank)

universe u

variable {F F' C C' : Type u}

/-! ## Something beside each reference -/

/-- A layer with its registers changed by `regs`, and each content by `f`. -/
def Layer.map (regs : List (Ref F) → List (Ref F')) (f : C → C') (e : Layer F C) : Layer F' C' :=
  ⟨regs e.regs, e.own, fun v => (e.back v).map (Option.map f)⟩

/-- Contents, each changed by `f`. -/
def Contents.map (f : C → C') (K : Contents F C) : Contents F C' :=
  ⟨fun v => (K.store v).map f, K.layers.map (Layer.map id f)⟩

/-- A record with its content changed by `f`. -/
def mapRecord (f : C → C') (record : (_ : ℕ) × Option C) : (_ : ℕ) × Option C' :=
  ⟨record.1, record.2.map f⟩

/-- A heap with each content changed by `f`, in the store and in the records. -/
def mapped (f : C → C') (H : Heap ℕ C) : Heap ℕ C' :=
  ⟨fun v => (H.store v).map f, H.log.map (mapRecord f)⟩

section Map

variable (regs : List (Ref F) → List (Ref F')) (f : C → C')

theorem record_map (bar w : ℕ) (s : Option C) (ls : List (Layer F C)) :
    (record bar w s ls).map (Layer.map regs f) =
      record bar w (s.map f) (ls.map (Layer.map regs f)) := by
  cases ls with
  | nil => rfl
  | cons e older =>
    refine congrArg (· :: older.map (Layer.map regs f))
      (congrArg (Layer.mk (regs e.regs) e.own) (funext fun v => ?_))
    show ((e.back v).or (if v = w ∧ w < max e.own bar then some s else none)).map (Option.map f) =
      ((e.back v).map (Option.map f)).or (if v = w ∧ w < max e.own bar then some (s.map f) else none)
    cases e.back v with
    | none =>
      by_cases here : v = w ∧ w < max e.own bar
      · rw [ite_eq_left here, ite_eq_left here]
        rfl
      · rw [ite_eq_right here, ite_eq_right here]
        rfl
    | some => rfl

theorem cutNewest_map (tidy : Bool) (bar : ℕ) : ∀ ls : List (Layer F C),
    (cutNewest tidy bar ls).map (Layer.map regs f) =
      cutNewest tidy bar (ls.map (Layer.map regs f))
  | [] | [_] => rfl
  | newer :: older :: rest => by
    refine congrArg (· :: rest.map (Layer.map regs f))
      (congrArg (Layer.mk (regs older.regs) older.own) (funext fun v => ?_))
    show (if tidy = true ∧ max older.own bar ≤ v then none
      else (older.back v).or (newer.back v)).map (Option.map f) =
        if tidy = true ∧ max older.own bar ≤ v then none
        else ((older.back v).map (Option.map f)).or ((newer.back v).map (Option.map f))
    split
    · rfl
    · cases older.back v <;> rfl

/-- An operation does the same with what stands beside the references and without it. -/
theorem Contents.step_map (K : Contents F C) (l : Layered F) (op : Op F) (after : ℕ → Option C) :
    (K.step l op after).map f = (K.map f).step l op fun v => (after v).map f := by
  by_cases controls : op.Controls
  · cases op with
    | save => rfl
    | retry =>
      obtain ⟨store, layers⟩ := K
      cases layers with
      | nil => rfl
      | cons e older =>
        refine congrArg (Contents.mk · (older.map (Layer.map id f))) (funext fun v => ?_)
        show ((e.back v).getD (store v)).map f =
          ((e.back v).map (Option.map f)).getD ((store v).map f)
        cases e.back v <;> rfl
    | cut n =>
      exact congrArg (Contents.mk fun v => (K.store v).map f)
        (Function.Semiconj.iterate_right (cutNewest_map id f l.tidy l.bar) n K.layers)
    | _ => exact controls.elim
  · rw [K.step_of_free l controls, (K.map f).step_of_free l controls]
    refine congrArg (Contents.mk fun v => (after v).map f) ?_
    rcases written l.state op with _ | ⟨w, _ | _⟩
    · rfl
    · rfl
    · exact record_map id f l.bar w (K.store w) K.layers

theorem Contents.finds_map (K : Contents F C) (j v : ℕ) :
    (K.map f).finds j v = (K.finds j v).map f := by
  have back (ls : List (Layer F C)) :
      givenBack (ls.map (Layer.map id f)) v = (givenBack ls v).map (Option.map f) := by
    induction ls with
    | nil => rfl
    | cons e ls ih =>
      show (givenBack (ls.map (Layer.map id f)) v).or ((e.back v).map (Option.map f)) =
        ((givenBack ls v).or (e.back v)).map (Option.map f)
      rw [ih]
      cases givenBack ls v <;> rfl
  show (givenBack ((K.layers.map (Layer.map id f)).take j) v).getD ((K.store v).map f) =
    ((givenBack (K.layers.take j) v).getD (K.store v)).map f
  rw [← List.map_take, back]
  cases givenBack (K.layers.take j) v <;> rfl

theorem selected_map (takes : ℕ → ℕ → Bool) (start : ℕ) (log : List ((_ : ℕ) × Option C)) :
    selected takes start (log.map (mapRecord f)) = (selected takes start log).map (mapRecord f) := by
  induction log generalizing start with
  | nil => rfl
  | cons record rest ih =>
    rw [List.map_cons, selected_cons, selected_cons, ih]
    show (if takes start record.1 = true then _ else _) = _
    split <;> rfl

theorem dlookup_mapRecord (v : ℕ) (log : List ((_ : ℕ) × Option C)) :
    (log.map (mapRecord f)).dlookup v = (log.dlookup v).map (Option.map f) := by
  induction log with
  | nil => rfl
  | cons record rest ih =>
    obtain ⟨w, old⟩ := record
    by_cases here : v = w
    · subst here
      rw [List.dlookup_cons_eq]
      exact List.dlookup_cons_eq ..
    · rw [List.dlookup_cons_ne _ _ here, ← ih]
      exact List.dlookup_cons_ne _ _ here

theorem layersOf_map (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C)) :
    ∀ (top : ℕ) (live : List (Choice F)) (owns : List ℕ),
      (layersOf takes log top live owns).map (Layer.map regs f) =
        layersOf takes (log.map (mapRecord f)) top (live.map fun e => ⟨e.mark, regs e.regs⟩) owns
  | _, [], _ | _, _ :: _, [] => rfl
  | top, e :: live, own :: owns => by
    refine congrArg₂ List.cons (congrArg (Layer.mk (regs e.regs) own) (funext fun v => ?_))
      (layersOf_map takes log e.mark live owns)
    rw [← List.map_take, ← List.map_drop, selected_map]
    exact (dlookup_mapRecord f v _).symm

variable {f} {m : Late F}

theorem Late.contents_map (H : Heap ℕ C) :
    (m.contents H).map f = m.contents (mapped f H) :=
  congrArg (Contents.mk fun v => (H.store v).map f) ((layersOf_map id f _ H.log _ m.live m.own).trans
    (congrArg₂ (layersOf _ _ · · m.own) (List.length_map _).symm (List.map_id m.live)))

theorem undoneTo_map (takes : ℕ → ℕ → Bool) (mark : ℕ) (H : Heap ℕ C) :
    mapped f (undoneTo takes mark H) = undoneTo takes mark (mapped f H) := by
  refine congrArg₂ MarkedUndoLog.Logged.mk (funext fun v => ?_) (List.map_take ..)
  rw [undoneTo_store, undone_eq]
  show _ = ((selected takes mark ((H.log.map _).drop mark)).dlookup v).getD _
  rw [← List.map_drop, selected_map, dlookup_mapRecord]
  cases (selected takes mark (H.log.drop mark)).dlookup v <;> rfl

theorem Late.carry_map (op : Op F) (after : ℕ → Option C) (H : Heap ℕ C) :
    mapped f (m.carry op after H) = m.carry op (fun v => (after v).map f) (mapped f H) := by
  by_cases controls : op.Controls
  · cases op with
    | save | cut => rfl
    | retry =>
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      cases live <;> cases own <;> first | rfl | exact undoneTo_map ..
    | _ => exact controls.elim
  · rw [Late.carry_of_free controls, Late.carry_of_free controls]
    refine congrArg (MarkedUndoLog.Logged.mk fun v => (after v).map f) ?_
    rcases written m.toState op with _ | ⟨w, _ | _⟩
    · rfl
    · rfl
    · exact List.map_append

end Map

/-! ## Terms with a mark -/

/-- **A content is a term, with a mark beside it or without one.** It mentions the variables that
occur in the term. The locations of a located term are among them. -/
def Ref.marking (F : Type u) : Marking ℕ (Ref F × Bool) where
  mentions c v := Reaches (fun _ => none) c.1 (.var v)
  marked c := c.2 = true

theorem Ref.Within.mentions {reads assigns : ℕ → Prop} {r : Ref F} {v : ℕ}
    (within : r.Within reads assigns) (mentions : Reaches (fun _ => none) r (.var v)) : reads v := by
  cases mentions.within nofun within with | var read => exact read

/-- A term that has moved mentions the places of what it mentioned. -/
theorem mentions_move {place : ℕ → ℕ} {r : Ref F} {p : ℕ}
    (mentions : Reaches (fun _ => none) (r.move place) (.var p)) :
    ∃ v, Reaches (fun _ => none) r (.var v) ∧ place v = p :=
  ((within_of_closed (P := Reaches (fun _ => none) r) (fun _ _ => Reaches.trans) r .here).move
    (reads' := fun p => ∃ v, Reaches (fun _ => none) r (.var v) ∧ place v = p)
    (assigns' := fun _ => True) (fun v h => ⟨v, h, rfl⟩) fun _ _ _ => trivial).mentions mentions

/-- **What an operation leaves in the store**, if it does not save, retry or cut. `σ` has the contents
before, with their marks, and `after` has them afterwards. The terms are those of the machine. A
variable that is not written keeps its content with the mark. -/
structure Leaves (c : State F) (σ : ℕ → Option (Ref F × Bool)) (op : Op F)
    (after : ℕ → Option (Ref F × Bool)) : Prop where
  terms : ∀ v, (after v).map Prod.fst = (step c op).1.heap.store v
  stays : ∀ v < c.next, (∀ undone, written c op ≠ some (v, undone)) → after v = σ v

/-- What the store has after an operation that gives one mark, `mark`, to what it writes and to what is
new. -/
def marking (c : State F) (σ : ℕ → Option (Ref F × Bool)) (op : Op F) (mark : Bool) (v : ℕ) :
    Option (Ref F × Bool) :=
  if v < c.next ∧ (written c op).map Prod.fst ≠ some v then σ v
  else ((step c op).1.heap.store v).map fun r => (r, mark)

section Leaves

variable {c : State F} {σ after : ℕ → Option (Ref F × Bool)} {op : Op F} {w : ℕ} {undone mark : Bool}

theorem leaves_marking (same : ∀ v, (σ v).map Prod.fst = c.heap.store v) (free : ¬ op.Controls)
    (mark : Bool) : Leaves c σ op (marking c σ op mark) := by
  refine ⟨fun v => ?_, fun v lt unwritten => ite_eq_left ⟨lt, fun eq => ?_⟩⟩
  · by_cases old : v < c.next ∧ (written c op).map Prod.fst ≠ some v
    · rw [marking, ite_eq_left old, same, store_of_unwritten free old.1 fun _ wrote =>
        old.2 (congrArg (Option.map Prod.fst) wrote)]
    · rw [marking, ite_eq_right old]
      cases (step c op).1.heap.store v <;> rfl
  · obtain ⟨⟨_, undone⟩, wrote, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact unwritten undone wrote

theorem marking_written (wrote : written c op = some (w, undone)) :
    marking c σ op mark w = ((step c op).1.heap.store w).map fun r => (r, mark) :=
  ite_eq_right fun old => old.2 (congrArg (Option.map Prod.fst) wrote)

end Leaves

/-! ## The readers of a machine with layers -/

/-- The readers of a machine with layers, in contents with marks. -/
def Layered.readers (l : Layered F) (K : Contents F (Ref F × Bool)) : Readers ℕ (Ref F × Bool) where
  last := l.layers.length
  knows := l.InReach
  finds := K.finds

/-- **`K` has the contents of the machine, each with a mark or without, and the marks are enough**:
in what each reader finds, every cycle through a variable that it can get at passes a mark. -/
structure Layered.Safe (l : Layered F) (K : Contents F (Ref F × Bool)) : Prop where
  same : K.map Prod.fst = l.contents
  safe : (Ref.marking F).Safe (l.readers K)

section Layered

variable {l l' : Layered F} {K K' : Contents F (Ref F × Bool)} {op : Op F} {was : ℕ → ℕ} {j v w : ℕ}
  {undone : Bool} {after : ℕ → Option (Ref F × Bool)}

theorem Layered.finds_same (same : K.map Prod.fst = l.contents) (j v : ℕ) :
    (K.finds j v).map Prod.fst = (l.reader j).store v := by
  rw [← Contents.finds_map, same, Layered.finds_eq]

/-- What a reader can get at leads only to what it can get at. -/
theorem Layered.closed_readers (same : K.map Prod.fst = l.contents) (j : ℕ) :
    (Ref.marking F).Closed (K.finds j) (l.InReach j) := by
  rintro v w got ⟨c, found, mentions⟩
  have here := (Layered.finds_same same j v).symm
  rw [found] at here
  exact (got.within here).mentions mentions

theorem Layered.InOrder.fits_same (ordered : l.InOrder) (same : K.map Prod.fst = l.contents) :
    K.Fits l := by
  have layers : K.layers.map (Layer.map id Prod.fst) = l.layers := congrArg Contents.layers same
  refine ⟨?_, fun e mem v some => ordered.low (e.map id Prod.fst)
    (layers ▸ List.mem_map_of_mem mem) v fun none => some (Option.map_eq_none_iff.1 none)⟩
  rw [← layers, List.map_map]
  rfl

/-- **The readers stand in a row**: what a newer one can get at, an older one can get at too, or it
finds the same there. -/
theorem Layered.InOrder.row (ordered : l.InOrder) (same : K.map Prod.fst = l.contents) :
    (Ref.marking F).Row (l.readers K) where
  closed j _ := Layered.closed_readers same j
  passes j lt v := by
    rintro ⟨i, le, got⟩
    have fits := ordered.fits_same same
    obtain ⟨e, at_j, bound⟩ := fits.exists_layer lt
    by_cases below : v < (l.reader (j + 1)).next
    · exact .inl (ordered.older got (Nat.le_succ_of_le le) lt below)
    · have none : e.back v = none := by_contra fun some =>
        below (bound ▸ fits.low e (List.mem_of_getElem? at_j) v some)
      exact .inr ((K.finds_succ at_j v).trans (by rw [none]; rfl))

/-- **The marks stay enough when each reader is one that was there before**, and finds the same. -/
theorem Layered.Safe.of_same (safe : l.Safe K) (ordered : l.InOrder) (allocated : l.Allocated)
    (readers : l.SameReaders l' was) (same : K'.map Prod.fst = l'.contents)
    (finds : ∀ j ≤ l'.layers.length, ∀ v < (l.reader (was j)).next,
      K'.finds j v = K.finds (was j) v) : l'.Safe K' :=
  ⟨same, safe.safe.change (ordered.row safe.same) (fun j _ => Layered.closed_readers same j)
    fun j le => ⟨was j, readers.inside j le, fun v got' =>
      have got := readers.reach ordered allocated got'
      .inl ⟨⟨was j, Nat.le_refl _, got⟩, finds j le v (allocated _ v got)⟩⟩⟩

/-- So it is after a save, a retry and a cut. -/
theorem Layered.Safe.control (safe : l.Safe K) (ordered : l.InOrder) (allocated : l.Allocated)
    (controls : op.Controls) (after : ℕ → Option (Ref F × Bool)) :
    (l.step op).Safe (K.step l op after) := by
  obtain ⟨was, readers, _, _, finds⟩ := ordered.control controls
  refine safe.of_same ordered allocated readers ?_
    (finds _ K (ordered.fits_same safe.same) after)
  rw [K.step_map, safe.same, l.contents_step]
  cases op with
  | save | retry | cut => rfl
  | _ => exact controls.elim

/-- What the contents are after an operation. -/
theorem Contents.step_same (same : K.map Prod.fst = l.contents)
    (leaves : Leaves l.state K.store op after) :
    (K.step l op after).map Prod.fst = (l.step op).contents := by
  rw [K.step_map, same, funext leaves.terms, l.contents_step]

/-- **A write of the program is a write for the readers.** -/
theorem Layered.Safe.written (safe : l.Safe K) (ordered : l.InOrder) (allocated : l.Allocated)
    (leaves : Leaves l.state K.store op after)
    (wrote : AssignableArguments.written l.state op = some (w, undone)) :
    (Ref.marking F).Written (l.readers K) ((l.step op).readers (K.step l op after)) w (after w)
      (undone = false) := by
  have free := free_of_written wrote
  have length := l.length_free free
  have old {j v : ℕ} (le : j ≤ (l.step op).layers.length) (got : (l.step op).InReach j v) :
      v < l.next := by
    have lt := (allocated.reach_free ordered free got).1
    cases j with
    | zero =>
      rw [Layered.reader, View.reader_zero, (l.step_of_free free).2] at lt
      exact lt.trans_eq ((step_effect l.state op).next_of_written wrote)
    | succ j => exact lt.trans_le (ordered.next_free free (length ▸ le))
  refine ⟨Nat.le_of_eq length, fun j _ => Layered.closed_readers
    (Contents.step_same safe.same leaves) j, fun j le v got =>
      (allocated.reach_free ordered free got).2.resolve_right (Nat.not_le.2 (old le got)),
    fun j le v got => ?_⟩
  refine ((ordered.fits_same safe.same).finds_free ordered free (length ▸ le)
    (leaves.stays v (old le got))).imp_right ?_
  rintro ⟨undone', wrote', eq, last⟩
  cases wrote.symm.trans wrote'
  exact ⟨rfl, eq, last.imp_right fun last =>
    last.resolve_right (Nat.not_le.2 (allocated.reach_free ordered free got).1)⟩

/-- **The marks stay enough when nothing is written.** A new variable needs no mark: what it holds
was there before it. -/
theorem Layered.Safe.unwritten (safe : l.Safe K) (ordered : l.InOrder) (allocated : l.Allocated)
    (free : ¬ op.Controls) (leaves : Leaves l.state K.store op after)
    (none : AssignableArguments.written l.state op = none) :
    (l.step op).Safe (K.step l op after) := by
  have same' := Contents.step_same safe.same leaves
  have closed := fun j => Layered.closed_readers same' j
  have row := ordered.row safe.same
  have length := l.length_free free
  have goes := allocated.speaks.of_step (op := op) fun same => free (same ▸ trivial)
  have finds {j v : ℕ} (le : j ≤ l.layers.length) (got : (l.step op).InReach j v) (lt : v < l.next) :
      (K.step l op after).finds j v = K.finds j v :=
    ((ordered.fits_same safe.same).finds_free ordered free le (leaves.stays v lt)).resolve_right
      fun ⟨_, wrote, _⟩ => nomatch none.symm.trans wrote
  refine ⟨same', safe.safe.change row (fun j _ => closed j)
    fun j (le : j ≤ (l.step op).layers.length) => ⟨j, le.trans_eq length, fun v got => ?_⟩⟩
  have le := le.trans_eq length
  obtain ⟨lt, known⟩ := allocated.reach_free ordered free got
  rcases known with ⟨i, le', got'⟩ | above
  · exact .inl ⟨⟨i, le', got'⟩, finds le got ((allocated i v got').trans_le
      ((ordered.next_le (Nat.zero_le i) (le'.trans le)).trans_eq (by
        rw [Layered.reader, View.reader_zero])))⟩
  -- Only the computation knows a new variable. What this holds is older, and leads only to what is.
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => exact absurd (lt.trans_le (ordered.next_free free le)) (Nat.not_lt.2 above)
  have now (u : ℕ) : (K.step l op after).finds 0 u = after u := by
    rw [K.step_of_free l free]
    rfl
  have older {u x : ℕ} {c : Ref F × Bool} (above : l.next ≤ u)
      (got : (l.step op).InReach 0 u) (found : after u = some c)
      (mentions : (Ref.marking F).mentions c x) : x < u := by
    have lt := (allocated.reach_free ordered free got).1
    rw [Layered.reader, View.reader_zero, (l.step_of_free free).2] at lt
    refine (goes.older u c.1 above lt ?_).mentions mentions
    rw [← leaves.terms u, found]
    rfl
  refine .inr fun c found back => (not_leadsBack
    (known := fun u => (l.step op).InReach 0 u ∧ u < v) (fun u mentions => ?_) (fun a b here edge => ?_)
    (fun h => Nat.lt_irrefl v h.2) back).elim
  · exact ⟨closed 0 v u got ⟨c, found, mentions⟩, older above got (now v ▸ found) mentions⟩
  · refine ⟨closed 0 a b here.1 edge.edge, ?_⟩
    obtain ⟨c', found', _, mentions⟩ := edge
    rcases Nat.lt_or_ge a l.next with old | new
    · have got' := ((allocated.reach_free ordered free here.1).2.resolve_right (Nat.not_le.2 old))
      obtain ⟨i, zero, got'⟩ := got'
      obtain rfl := Nat.le_zero.1 zero
      have found' := (finds (Nat.zero_le _) here.1 old).symm.trans found'
      have lt := allocated 0 b (Layered.closed_readers safe.same 0 a b got' ⟨c', found', mentions⟩)
      rw [Layered.reader, View.reader_zero] at lt
      exact lt.trans_le above
    · exact (older new here.1 (now a ▸ found') mentions).trans here.2

/-- **The marks stay enough when the contents move with their marks**: what a reader finds at the
place of a variable that it could get at has a mark if the content that it found there before had
one. -/
theorem Layered.Safe.collect (safe : l.Safe K) (allocated : l.Allocated)
    {stays reached : ℕ → Prop} {place : ℕ → ℕ} (collected : l.Collected l' stays reached place)
    (same : K'.map Prod.fst = l'.contents)
    (marks : ∀ j v, l.InReach j v → ∀ c, K.finds j v = some c → c.2 = true →
      ∀ c', K'.finds j (place v) = some c' → c'.2 = true) : l'.Safe K' := by
  obtain ⟨length, moved, only⟩ := collected.reach allocated
  refine ⟨same, fun j (le : j ≤ l'.layers.length) p got' => ?_⟩
  obtain ⟨v, got, rfl⟩ := only j p got'
  refine (safe.safe j (le.trans_eq length)).move (N := Ref.marking F) (place := place)
    (τ := K'.finds j) (Layered.closed_readers safe.same j) (fun v w got got' eq => ?_)
    (fun v got d found => ?_) (place v) ⟨v, got, rfl⟩
  · have stay := (moved j v got).1
    have stay' := (moved j w got').1
    rcases Nat.lt_trichotomy v w with lt | same | lt
    · exact absurd eq (Nat.ne_of_lt (collected.order v w stay stay' lt))
    · exact same
    · exact absurd eq.symm (Nat.ne_of_lt (collected.order w v stay' stay lt))
  · have eq := (Layered.finds_same same j (place v)).trans (moved j v got).2.2
    rw [← Layered.finds_same safe.same, found] at eq
    cases found' : K.finds j v with
    | none => rw [found'] at eq; cases eq
    | some c =>
      rw [found'] at eq
      exact ⟨c, found', fun mark => marks j v got c found' mark d found, fun p mentions =>
        mentions_move (Option.some.inj eq ▸ mentions)⟩

end Layered

/-! ## The machine that decides at the retry -/

/-- The readers of the machine, in a heap whose contents have marks. -/
def Late.readers (m : Late F) (H : Heap ℕ (Ref F × Bool)) : Readers ℕ (Ref F × Bool) where
  last := m.live.length
  knows := m.layered.InReach
  finds := (m.contents H).finds

/-- **`H` is the heap of the machine, with a mark beside each content or without one, and the marks
are enough**: in what each reader finds, every cycle through a variable that it can get at passes a
mark. -/
structure Late.Safe (m : Late F) (H : Heap ℕ (Ref F × Bool)) : Prop where
  same : mapped Prod.fst H = m.heap
  safe : (Ref.marking F).Safe (m.readers H)

/-- **The rule.** What an operation writes has a mark if it needs one: if it leads back to the variable
through contents without a mark, or if the write is for good, the term has a variable, and some reader
finds a content that is not the present one in another variable that it can get at. -/
structure Late.Marks (m : Late F) (H : Heap ℕ (Ref F × Bool)) (op : Op F)
    (after : ℕ → Option (Ref F × Bool)) : Prop extends Leaves m.toState H.store op after where
  rule : ∀ w undone, written m.toState op = some (w, undone) → ∀ c, after w = some c →
    (Ref.marking F).Needs (m.readers H) w (undone = false) c → c.2 = true

section Late

variable {m : Late F} {H : Heap ℕ (Ref F × Bool)} {op : Op F} {w : ℕ} {undone : Bool}
  {after : ℕ → Option (Ref F × Bool)}

theorem Late.Noted.readers_eq (noted : m.Noted) : m.layered.readers (m.contents H) = m.readers H :=
  congrArg (Readers.mk · _ _) (length_layersOf noted.length)

theorem Late.Safe.layered (safe : m.Safe H) (noted : m.Noted) :
    m.layered.Safe (m.contents H) :=
  ⟨(Late.contents_map H).trans (congrArg m.contents safe.same), noted.readers_eq ▸ safe.safe⟩

theorem Late.Safe.of_layered (safe : m.layered.Safe (m.contents H)) (noted : m.Noted)
    (same : mapped Prod.fst H = m.heap) : m.Safe H :=
  ⟨same, noted.readers_eq ▸ safe.safe⟩

theorem Late.Safe.length (safe : m.Safe H) : H.log.length = m.heap.log.length :=
  (List.length_map _).symm.trans (congrArg (fun H => H.log.length) safe.same)

/-- What the operation leaves in the heap, but for the marks, is what the machine has. -/
theorem Late.Noted.carry_same (noted : m.Noted) (same : mapped Prod.fst H = m.heap)
    (leaves : ¬ op.Controls → Leaves m.toState H.store op after) :
    mapped Prod.fst (m.carry op after H) = (m.step op).heap := by
  rw [Late.carry_map, same, ← Late.carry_heap noted.length]
  by_cases controls : op.Controls
  · exact Late.carry_of_controls controls ..
  · rw [funext (leaves controls).terms]

/-- The alternatives make no difference for what an operation leaves in the store. -/
theorem Leaves.layered (leaves : Leaves m.toState H.store op after) (free : ¬ op.Controls) :
    Leaves m.layered.state (m.contents H).store op after :=
  ⟨fun v => (leaves.terms v).trans (congrArg (fun c : View F => c.store v)
      (step_unseen m.toState [] [] (fun _ => false) free).2).symm,
    (written_unseen m.toState [] [] (fun _ => false) op).symm ▸ leaves.stays⟩

/-- **With these marks the marks stay enough**, for every reader, whatever the operation is. -/
theorem Late.Safe.step (safe : m.Safe H) (noted : m.Noted) (allocated : m.layered.Allocated)
    (marks : ¬ op.Controls → m.Marks H op after) : (m.step op).Safe (m.carry op after H) := by
  refine .of_layered ?_ (noted.step op)
    (noted.carry_same safe.same fun free => (marks free).toLeaves)
  rw [Late.contents_step noted op safe.length, ← (Late.layered_step noted op).2]
  have layered := safe.layered noted
  by_cases controls : op.Controls
  · exact layered.control noted.inOrder allocated controls after
  · have leaves := (marks controls).toLeaves.layered controls
    have rule := (marks controls).rule
    rw [← written_unseen m.toState [] [] (fun _ => false) op] at rule
    cases wrote : AssignableArguments.written m.layered.state op with
    | none => exact layered.unwritten noted.inOrder allocated controls leaves wrote
    | some write =>
      refine ⟨Contents.step_same layered.same leaves, (layered.written noted.inOrder allocated
        leaves wrote).safe (noted.inOrder.row layered.same) layered.safe ?_⟩
      rw [noted.readers_eq]
      exact rule _ _ wrote

/-- **The exact condition for a write.** The marks stay enough exactly when what is written has a mark
or does not lead back, in the contents that a reader finds, for each reader that can get at the
variable and finds there what is written. -/
theorem Late.Safe.write_iff (safe : m.Safe H) (noted : m.Noted) (allocated : m.layered.Allocated)
    (leaves : Leaves m.toState H.store op after) (wrote : written m.toState op = some (w, undone)) :
    let n := m.step op
    let K := m.carry op after H
    n.Safe K ↔ ∀ j ≤ m.live.length, n.layered.InReach j w → (n.contents K).finds j w = after w →
      ∀ c, after w = some c → (Ref.marking F).LeadsBack ((m.contents H).finds j) w c →
        c.2 = true := by
  intro n K
  have free := free_of_written wrote
  have layered := safe.layered noted
  rw [← written_unseen m.toState [] [] (fun _ => false) op] at wrote
  have iff := (layered.written noted.inOrder allocated (leaves.layered free) wrote).safe_iff
    (noted.inOrder.row layered.same) layered.safe
  rw [← Late.contents_step noted op safe.length, (Late.layered_step noted op).2,
    (noted.step op).readers_eq, noted.readers_eq] at iff
  have live : (m.step op).live = m.live := (m.toMachine.step_of_free free).2.1
  refine Iff.trans ⟨fun safe => safe.safe, .mk (noted.carry_same safe.same fun _ => leaves)⟩
    (iff.trans ?_)
  rw [← live]
  exact Iff.rfl

/-! ### Less to look at -/

theorem exists_of_givenBack {C : Type u} {ls : List (Layer F C)} {v : ℕ} {s : Option C}
    (back : givenBack ls v = some s) : ∃ e ∈ ls, e.back v = some s := by
  induction ls with
  | nil => cases back
  | cons e ls ih =>
    rcases Option.or_eq_some_iff.1 back with back | ⟨_, back⟩
    · exact (ih back).imp fun _ h => ⟨.tail _ h.1, h.2⟩
    · exact ⟨e, .head _, back⟩

/-- **What a reader finds in a variable** it holds now, or it stands in a record of an open
alternative. So the marks belong to the contents, in the store and in the records. -/
theorem Late.finds_origin {C : Type u} {H : Heap ℕ C} {j v : ℕ} {c : C}
    (found : (m.contents H).finds j v = some c) : H.store v = some c ∨
      ∃ e ∈ m.live, ∃ record ∈ H.log.drop e.mark, record.1 = v ∧ record.2 = some c := by
  have found : (givenBack ((m.contents H).layers.take j) v).getD (H.store v) = some c := found
  cases back : givenBack ((m.contents H).layers.take j) v with
  | none =>
    rw [back] at found
    exact .inl found
  | some s =>
    rw [back] at found
    obtain rfl : s = some c := found
    obtain ⟨l, mem, back⟩ := exists_of_givenBack back
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_take mem)
    obtain ⟨t, e, own, _, at_e, _, rfl⟩ := layersOf_getElem? at_i
    obtain ⟨n, at_n, _⟩ := mem_selected.1 (List.of_mem_dlookup (Option.mem_def.2 back))
    exact .inr ⟨e, List.mem_of_getElem? at_e, ⟨v, some c⟩, List.mem_of_getElem? (i := n)
      (List.getElem?_drop.trans (getElem?_between.1 at_n).1), rfl, rfl⟩

/-- **It is enough to look at the records** of the open alternatives: those that lie above the mark
of the oldest one. A write needs a mark only if the term leads back, or if the write is for good, the
term has a variable, and a record of another variable has a content that is not the present one. -/
theorem Late.Marks.of_records (leaves : Leaves m.toState H.store op after)
    (rule : ∀ w undone, written m.toState op = some (w, undone) → ∀ c, after w = some c →
      ((Ref.marking F).LeadsBack H.store w c ∨ undone = false ∧
        (∃ v, (Ref.marking F).mentions c v) ∧ ∃ e ∈ m.live, ∃ record ∈ H.log.drop e.mark,
          record.1 ≠ w ∧ ∃ c', record.2 = some c' ∧ H.store record.1 ≠ some c') → c.2 = true) :
    m.Marks H op after :=
  ⟨leaves, fun w undone wrote c found needs => rule w undone wrote c found <| needs.imp_right
    fun ⟨lasting, term, _, _, _, _, ne, c', found, other⟩ => ⟨lasting, term,
      (Late.finds_origin found).elim (fun now => (other now).elim)
        fun ⟨e, live, record, above, eq, old⟩ => ⟨e, live, record, above, eq ▸ ne, c', old,
          eq ▸ other⟩⟩⟩

/-- **When no alternative is open, the first part is the whole rule.** -/
theorem Late.Marks.of_no_alternative (none : m.live = []) (leaves : Leaves m.toState H.store op after)
    (rule : ∀ w undone, written m.toState op = some (w, undone) → ∀ c, after w = some c →
      (Ref.marking F).LeadsBack H.store w c → c.2 = true) : m.Marks H op after :=
  .of_records leaves fun w undone wrote c found needs => rule w undone wrote c found <|
    needs.resolve_right fun ⟨_, _, e, live, _⟩ => List.not_mem_nil (a := e) (none ▸ live)

/-- **A machine may mark every write for good of a term with a variable.** Then it looks at nothing
else there, and for a write that a retry undoes it sees whether the term leads back. -/
theorem Late.Marks.of_lasting (leaves : Leaves m.toState H.store op after)
    (lasting : ∀ w, written m.toState op = some (w, false) → ∀ c, after w = some c →
      (∃ v, (Ref.marking F).mentions c v) → c.2 = true)
    (undoable : ∀ w, written m.toState op = some (w, true) → ∀ c, after w = some c →
      (Ref.marking F).LeadsBack H.store w c → c.2 = true) : m.Marks H op after :=
  ⟨leaves, fun
    | w, true, wrote, c, found, needs => needs.elim (undoable w wrote c found) nofun
    | w, false, wrote, c, found, needs => lasting w wrote c found <| match needs with
      | .inl ⟨v, mentions, _⟩ => ⟨v, mentions⟩
      | .inr ⟨_, term, _⟩ => term⟩

/-- **The simplest rule: every term with a variable gets a mark when it is written.** -/
theorem Late.Marks.of_all (leaves : Leaves m.toState H.store op after)
    (all : ∀ w undone, written m.toState op = some (w, undone) → ∀ c, after w = some c →
      (∃ v, (Ref.marking F).mentions c v) → c.2 = true) : m.Marks H op after :=
  .of_lasting leaves (fun w => all w false) fun w wrote c found ⟨v, mentions, _⟩ =>
    all w true wrote c found ⟨v, mentions⟩

/-! ### Walks end -/

/-- **With enough marks every walk ends, for each reader**, from any variable that it can get at. A
walk stops at the marked contents that it has met before, and `met` are those that it has met. -/
theorem Late.Safe.walks_end (safe : m.Safe H) (noted : m.Noted) (allocated : m.layered.Allocated) :
    ∀ j ≤ m.live.length, ∀ met v, m.layered.InReach j v →
      Acc (fun q p => (Ref.marking F).Walk ((m.contents H).finds j) p q) (met, v) := by
  have row := noted.inOrder.row (safe.layered noted).same
  rw [noted.readers_eq] at row
  exact safe.safe.walks_end row fun j _ =>
    (Set.finite_Iio (m.layered.reader j).next).subset fun v h => allocated j v h.1

end Late

/-! ## Runs with collections -/

/-- **A run with marks.** It is a run of the machine (`Late.Run`), and beside the machine it has the
heap with the marks. An operation of the program gives the marks of `Late.Marks`. A save, a retry and
a cut do to this heap what they do to that of the machine. A collection may leave any heap that has
the contents of the machine, if no mark is lost: what a reader finds at the place of a variable has a
mark if the content that it found there before had one. -/
inductive Late.MarkedRun : Late F → Heap ℕ (Ref F × Bool) → List (Op F) → List (Out F) → Late F →
    Heap ℕ (Ref F × Bool) → List (Op F) → Prop
  | done {m : Late F} {H : Heap ℕ (Ref F × Bool)} {rest : List (Op F)} : MarkedRun m H rest [] m H rest
  | step {m n : Late F} {H K : Heap ℕ (Ref F × Bool)} {op : Op F} {ops rest : List (Op F)}
      {out : List (Out F)} (after : ℕ → Option (Ref F × Bool)) :
      (¬ op.Controls → m.Marks H op after) →
      MarkedRun (m.step op) (m.carry op after H) ops out n K rest →
      MarkedRun m H (op :: ops) ((AssignableArguments.step m.toState op).2 :: out) n K rest
  | forget {m n : Late F} {H K : Heap ℕ (Ref F × Bool)} {c' : State F} {gone : Gone}
      {ops rest : List (Op F)} {out : List (Out F)} : Spares gone ops →
      Forgotten gone m.toState c' → MarkedRun {m with toState := c'} H ops out n K rest →
      MarkedRun m H ops out n K rest
  | collect {m m' n : Late F} {H H' K : Heap ℕ (Ref F × Bool)} {stays reached : ℕ → Prop}
      {place : ℕ → ℕ} {ops rest : List (Op F)} {out : List (Out F)} :
      m.layered.Collected m'.layered stays reached place → m'.Noted →
      mapped Prod.fst H' = m'.heap →
      (∀ j v, m.layered.InReach j v → ∀ c, (m.contents H).finds j v = some c → c.2 = true →
        ∀ c', (m'.contents H').finds j (place v) = some c' → c'.2 = true) →
      MarkedRun m' H' ops out n K rest → MarkedRun m H ops out n K rest
  | higher {m n : Late F} {H K : Heap ℕ (Ref F × Bool)} {next : ℕ} {ops rest : List (Op F)}
      {out : List (Out F)} : m.next ≤ next →
      MarkedRun {m with next := next} H ops out n K rest → MarkedRun m H ops out n K rest

section Run

variable {m n : Late F} {H K : Heap ℕ (Ref F × Bool)} {ops rest : List (Op F)} {out : List (Out F)}

/-- Without the marks it is a run of the machine. So it gives the outputs that the machine gives
without marks and without collections (`Late.Run.outs_eq`). -/
theorem Late.MarkedRun.run (run : m.MarkedRun H ops out n K rest) : m.Run ops out n rest := by
  induction run with
  | done => exact .done
  | step _ _ _ ih => exact .step ih
  | forget spares forgotten _ ih => exact .forget spares forgotten ih
  | collect collected noted _ _ _ ih => exact .collect collected noted ih
  | higher le _ ih => exact .higher le ih

theorem Late.MarkedRun.trans {k : Late F} {L : Heap ℕ (Ref F × Bool)} {last : List (Op F)}
    {out' : List (Out F)} (first : m.MarkedRun H ops out k L rest)
    (second : k.MarkedRun L rest out' n K last) : m.MarkedRun H ops (out ++ out') n K last := by
  induction first with
  | done => exact second
  | step after marks _ ih => exact .step after marks (ih second)
  | forget spares forgotten _ ih => exact .forget spares forgotten (ih second)
  | collect collected noted same marks _ ih => exact .collect collected noted same marks (ih second)
  | higher le _ ih => exact .higher le (ih second)

theorem Late.Safe.forgotten (safe : m.Safe H) (noted : m.Noted) (allocated : m.layered.Allocated)
    {gone : Gone} {c' : State F} (forgotten : Forgotten gone m.toState c') :
    Late.Safe {m with toState := c'} H := by
  have same : mapped Prod.fst H = c'.heap := safe.same.trans (by cases forgotten; rfl)
  refine .of_layered ?_ (noted.forgotten forgotten) same
  refine (safe.layered noted).of_same noted.inOrder allocated
    (noted.layered_forgotten forgotten).sameReaders
    ((Late.contents_map H).trans (congrArg (Late.contents _) same)) fun j _ v _ => ?_
  have length := noted.length
  obtain ⟨⟨c, own, bar, rule⟩, notes⟩ := m
  cases forgotten with | intro _ later =>
  rw [shifted_zero]
  exact congrArg (Option.getD · _) ((later.layers (takenBack notes) H.log H.log.length length).givenBack
    j v)

theorem Late.Safe.higher (safe : m.Safe H) (noted : m.Noted) (allocated : m.layered.Allocated)
    {next : ℕ} (le : m.next ≤ next) : Late.Safe {m with next := next} H :=
  .of_layered ((safe.layered noted).of_same noted.inOrder allocated
    (Layered.sameReaders_higher _ le) (safe.layered noted).same fun j _ v _ => by
      rw [shifted_zero]
      rfl) (noted.higher le) safe.same

/-- **With these marks every cycle passes a mark, for every reader, all through a run**, whatever the
program stores for good, and however often the machine is collected on the way. -/
theorem Late.MarkedRun.safe (run : m.MarkedRun H ops out n K rest) (noted : m.Noted)
    (allocated : m.layered.Allocated) (safe : m.Safe H) : n.Safe K := by
  induction run with
  | done => exact safe
  | step after marks _ ih =>
    exact ih (noted.step _) (noted.allocated_step allocated _) (safe.step noted allocated marks)
  | forget _ forgotten _ ih =>
    exact ih (noted.forgotten forgotten)
      ((noted.layered_forgotten forgotten).sameReaders.allocated noted.inOrder allocated)
      (safe.forgotten noted allocated forgotten)
  | collect collected noted' same marks _ ih =>
    exact ih noted' (collected.allocated allocated) (.of_layered ((safe.layered noted).collect
      allocated collected ((Late.contents_map _).trans (congrArg (Late.contents _) same)) marks)
      noted' same)
  | higher le _ ih =>
    exact ih (noted.higher le) ((Layered.sameReaders_higher _ le).allocated noted.inOrder allocated)
      (safe.higher noted allocated le)

/-- At the start nothing is stored, and no mark is missing. -/
theorem Late.Safe.empty (rule : Rule F) : Late.Safe {rule := rule} ⟨fun _ => none, []⟩ :=
  ⟨rfl, fun _ zero _ _ cycle => by
    obtain ⟨_, ⟨_, found, _⟩, _⟩ := TransGen.head'_iff.1 (Nat.le_zero.1 zero ▸ cycle)
    cases found⟩

/-- **From the start**: in the heap that a run comes to no cycle is without a mark, for the
computation and for each open alternative, among all that it can get at. -/
theorem marked_run {rule : Rule F}
    (run : Late.MarkedRun {rule := rule} ⟨fun _ => none, []⟩ ops out n K rest) :
    mapped Prod.fst K = n.heap ∧ ∀ j ≤ n.live.length, ∀ v, n.layered.InReach j v →
      ¬ TransGen ((Ref.marking F).Blind ((n.contents K).finds j)) v v :=
  have ⟨same, safe⟩ := run.safe .empty (Late.allocated_empty rule) (.empty rule)
  ⟨same, safe⟩

/-- **So all walks end after a run from the start**, for the computation and for each open alternative,
from any variable that it can get at. -/
theorem marked_run_walks_end {rule : Rule F}
    (run : Late.MarkedRun {rule := rule} ⟨fun _ => none, []⟩ ops out n K rest) :
    ∀ j ≤ n.live.length, ∀ met v, n.layered.InReach j v →
      Acc (fun q p => (Ref.marking F).Walk ((n.contents K).finds j) p q) (met, v) :=
  have allocated := Late.allocated_empty rule
  (run.safe .empty allocated (.empty rule)).walks_end (run.run.layered .empty).2
    (run.run.allocated .empty allocated)

/-- A heap in which every content gets the same mark is still the heap. -/
theorem mapped_marked (mark : Bool) (H : Heap ℕ (Ref F)) :
    mapped Prod.fst (mapped (fun r => (r, mark)) H) = H := by
  have some_of : ∀ s : Option (Ref F), (s.map fun r => (r, mark)).map Prod.fst = s
    | none | some _ => rfl
  exact congrArg₂ MarkedUndoLog.Logged.mk (funext fun v => some_of _) (List.map_map.trans
    ((List.map_congr_left fun record _ => congrArg (Sigma.mk record.1) (some_of _)).trans
      (List.map_id _)))

/-- **Each run of the machine has marks that obey the rule.** One may mark all that is written. -/
theorem Late.Run.exists_marked (run : m.Run ops out n rest) (noted : m.Noted) :
    ∀ H, mapped Prod.fst H = m.heap → ∃ K, m.MarkedRun H ops out n K rest := by
  induction run with
  | done => exact fun H _ => ⟨H, .done⟩
  | @step m n op ops rest out _ ih =>
    intro H same
    have leaves (free : ¬ op.Controls) :=
      leaves_marking (fun v => congrArg (fun K => K.store v) same) free true
    obtain ⟨K, run⟩ := ih (noted.step op) _ (noted.carry_same same leaves)
    refine ⟨K, .step _ (fun free => .of_all (leaves free) fun w undone wrote c found _ => ?_) run⟩
    rw [marking_written wrote] at found
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
    rfl
  | forget spares forgotten _ ih =>
    intro H same
    obtain ⟨K, run⟩ := ih (noted.forgotten forgotten) H (same.trans (by cases forgotten; rfl))
    exact ⟨K, .forget spares forgotten run⟩
  | @collect m m' n _ _ _ _ _ _ collected noted' _ ih =>
    intro H same
    obtain ⟨K, run⟩ := ih noted' _ (mapped_marked true m'.heap)
    refine ⟨K, .collect collected noted' (mapped_marked true m'.heap)
      (fun j v _ _ _ _ c' found => ?_) run⟩
    rw [← Late.contents_map, Contents.finds_map] at found
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
    rfl
  | higher le _ ih =>
    intro H same
    obtain ⟨K, run⟩ := ih (noted.higher le) H same
    exact ⟨K, .higher le run⟩

end Run

/-! ### The collector moves each content with its mark -/

/-- What the collector makes of a heap whose contents say more than the terms, as those with a mark
do. A variable that stays goes to its place with the content `now`, and the log has the records that
`keeps` selects. `move` says what becomes of a content. -/
def movedHeap (move : C → C) (H : Heap ℕ C) (now : ℕ → Option C) (keeps : ℕ → Bool)
    (place back : ℕ → ℕ) : Heap ℕ C :=
  ⟨fun p => (now (back p)).map move, compactLog move keeps place 0 H.log⟩

section Collector

variable {m n : Late F} {H K : Heap ℕ (Ref F × Bool)} {ops rest : List (Op F)} {out : List (Out F)}
  {stays : ℕ → Prop} {got : ℕ → ℕ → Prop} {upTo : ℕ → ℕ} {now : ℕ → Option (Ref F × Bool)}
  {keeps : ℕ → Bool} {place back boundary : ℕ → ℕ} {next : ℕ}

theorem movedHeap_same {H : Heap ℕ C} {now : ℕ → Option C} {f : C → Ref F} {move : C → C}
    (same : mapped f H = m.heap) (moves : ∀ c, f (move c) = (f c).move place) :
    mapped f (movedHeap move H now keeps place back) =
      (m.compact (fun v => (now v).map f) keeps place back boundary next).heap := by
  have moved (s : Option C) : (s.map move).map f = (s.map f).map (Ref.move place) := by
    cases s with
    | none => rfl
    | some c => exact congrArg some (moves c)
  refine congrArg₂ MarkedUndoLog.Logged.mk (funext fun p => moved _) ?_
  show _ = (selected (fun i _ => keeps i) 0 m.heap.log).map _
  rw [← same]
  refine List.map_map.trans (Eq.trans ?_ (congrArg _ (selected_map f _ 0 H.log).symm))
  rw [List.map_map]
  exact List.map_congr_left fun record _ => congrArg (Sigma.mk (place record.1)) (moved _)

/-- **What a reader finds after the collection**: at the place of a variable the content that it found
there before, moved. If only older ones can get at the variable, it finds what the reader number
`upTo v` found. -/
theorem Late.Noted.finds_moved {H : Heap ℕ C} {now : ℕ → Option C} {f : C → Ref F} (move : C → C)
    (noted : m.Noted) (same : mapped f H = m.heap)
    (enough : m.toMachine.Suffices (takenBack m.notes) stays got upTo (fun v => (now v).map f) keeps)
    (content : ∀ j v, got j v → now v = (m.contents H).finds (upTo v) v)
    (places : Places stays place back boundary m.next next) {k v : ℕ} (reached : got k v) {j : ℕ}
    (inside : j ≤ m.live.length) :
    let m' := m.compact (fun v => (now v).map f) keeps place back boundary next
    (m'.contents (movedHeap move H now keeps place back)).finds j (place v) =
      ((m.contents H).finds (max j (upTo v)) v).map move := by
  intro m'
  have records : H.log.map Sigma.fst = m.heap.log.map Sigma.fst := by
    rw [← same, mapped, List.map_map]
    rfl
  have length := length_layersOf (takes := takenBack m.notes) (log := H.log) (top := H.log.length)
    noted.length
  have length' := length_layersOf (takes := takenBack m'.notes) (log := (movedHeap move H now keeps
    place back).log) (top := (movedHeap move H now keeps place back).log.length)
      (noted.compacted (now := fun v => (now v).map f) (keeps := keeps) places).length
  induction j with
  | zero =>
    show (now (back (place v))).map _ = _
    rw [places.inverse v (enough.stay k v reached), content k v reached, Nat.zero_max]
  | succ i ih =>
    have ih := ih (Nat.le_of_succ_le inside)
    obtain ⟨l, at_i⟩ : ∃ l, (m.contents H).layers[i]? = some l :=
      ⟨_, List.getElem?_eq_getElem (inside.trans_eq length.symm)⟩
    obtain ⟨l', at_i'⟩ : ∃ l, (m'.contents (movedHeap move H now keeps place back)).layers[i]? =
        some l :=
      ⟨_, List.getElem?_eq_getElem ((inside.trans_eq (List.length_map _).symm).trans_eq
        length'.symm)⟩
    have back := enough.given_back noted.toNested places noted.takenBack_low
      (again := takenBack m'.notes) (fun _ _ _ _ => Bool.or_false _) move records ⟨k, reached⟩ at_i
      at_i'
    rw [Contents.finds_succ at_i', back, ih]
    by_cases first : upTo v ≤ i
    · rw [ite_eq_left first, Nat.max_eq_left first, Nat.max_eq_left (Nat.le_succ_of_le first),
        Contents.finds_succ at_i]
      cases l.back v <;> rfl
    · have lt := Nat.lt_of_not_le first
      rw [ite_eq_right first, Nat.max_eq_right lt, Nat.max_eq_right (Nat.le_of_lt lt)]
      rfl

/-- **A run may go on from what the collector leaves**, if this keeps enough of the machine
(`Machine.Suffices`) and each content has the mark that it had. A variable gets the content that the
reader number `upTo v` found in it, with the mark. -/
theorem Late.MarkedRun.compact (noted : m.Noted) (allocated : m.layered.Allocated)
    (same : mapped Prod.fst H = m.heap)
    (enough : m.toMachine.Suffices (takenBack m.notes) stays got upTo
      (fun v => (now v).map Prod.fst) keeps)
    (content : ∀ j v, got j v → now v = (m.contents H).finds (upTo v) v)
    (places : Places stays place back boundary m.next next)
    (run : Late.MarkedRun (m.compact (fun v => (now v).map Prod.fst) keeps place back boundary next)
      (movedHeap (Prod.map (Ref.move place) id) H now keeps place back) ops out n K rest) :
    m.MarkedRun H ops out n K rest := by
  obtain ⟨collected, noted'⟩ := noted.compact enough places
  refine .collect collected noted' (movedHeap_same same fun _ => rfl)
    (fun j v reach c found mark c' found' => ?_) run
  have reached := enough.covers.least allocated reach
  rw [noted.finds_moved _ same enough content places reached (reach.inside.trans_eq
    (length_layersOf noted.length)), Nat.max_eq_left (enough.first j v reached), found] at found'
  cases found'
  exact mark

/-- **Every state can be collected with its marks**, if all that a reader can get at is allocated.
Only what is needed stays, on the first places and in the old order. -/
theorem Late.Noted.exists_marked_compact (noted : m.Noted) (allocated : m.layered.Allocated)
    (same : mapped Prod.fst H = m.heap) : let got := m.layered.InReach
    ∃ (retained : Finset ℕ) (now : ℕ → Option (Ref F × Bool)) (keeps : ℕ → Bool),
      (∀ v, v ∈ retained ↔ ∃ j, got j v) ∧
      (∀ i, keeps i = true ↔ m.Needed (takenBack m.notes) got i) ∧
      ∀ {ops rest : List (Op F)} {out : List (Out F)} {n : Late F} {K : Heap ℕ (Ref F × Bool)},
        (m.compact (fun v => (now v).map Prod.fst) keeps (rank retained) (unrank retained)
          (rank retained) retained.card).MarkedRun
            (movedHeap (Prod.map (Ref.move (rank retained)) id) H now keeps (rank retained)
              (unrank retained)) ops out n K rest →
        m.MarkedRun H ops out n K rest := by
  intro got
  obtain ⟨retained, upTo, _, keeps, enough, _, stay, which⟩ :=
    noted.toNested.exists_retained _ allocated
  have found := fun v => Layered.finds_same (l := m.layered)
    ((Late.contents_map H).trans (congrArg m.contents same)) (upTo v) v
  exact ⟨retained, fun v => (m.contents H).finds (upTo v) v, keeps, stay, which,
    .compact noted allocated same {enough with content := fun _ v _ => found v} (fun _ _ _ => rfl)
      (places_rank retained m.next)⟩

/-- What comes back to `v` is decided by the marks of the alternatives, their numbers, and what `takes`
says of `v`. Their registers do not matter. -/
theorem givenBack_layersOf {takes takes' : ℕ → ℕ → ℕ → ℕ → Bool}
    {log : List ((_ : ℕ) × Option C)} {v : ℕ}
    (same : ∀ mark own i, takes mark own i v = takes' mark own i v) :
    ∀ (j top : ℕ) {live : List (Choice F)} {live' : List (Choice F')} (owns : List ℕ),
      live.map Choice.mark = live'.map Choice.mark →
      givenBack ((layersOf takes log top live owns).take j) v =
        givenBack ((layersOf takes' log top live' owns).take j) v
  | 0, _, _, _, _, _ | _ + 1, _, [], [], _, _ | _ + 1, _, _ :: _, _ :: _, [], _ => rfl
  | j + 1, _, ⟨mark, _⟩ :: _, ⟨_, _⟩ :: _, _ :: owns, marks => by
    obtain ⟨rfl, rest⟩ := List.cons.inj marks
    exact congrArg₂ Option.or (givenBack_layersOf same j mark owns rest)
      (dlookup_selected_congr fun _ => same ..)

/-- **So it may from a retry that uses its freedom** (`Late.Noted.retryFrom`). What it undoes gets the
old content with the mark that this had. -/
theorem Late.MarkedRun.retryFrom (noted : m.Noted) (same : mapped Prod.fst H = m.heap) {e : Choice F}
    {older : List (Choice F)} {own : ℕ} {owns : List ℕ} (live : m.live = e :: older)
    (numbers : m.own = own :: owns) {P f : ℕ} (own_le : own ≤ f)
    (since : f = own ∨ ∃ n ∈ m.notes, e.mark ≤ n.1 ∧ n.1 ≤ P ∧ f ≤ n.2)
    (below : ∀ j v, (m.step .retry).layered.InReach j v → v < f)
    (run : (m.retryFrom P f).MarkedRun
      (undoneTo (fun i v => decide (P ≤ i) || takenBack m.notes e.mark own i v) e.mark H)
      ops out n K rest) :
    m.MarkedRun H (.retry :: ops) ((AssignableArguments.step m.toState .retry).2 :: out) n K rest := by
  obtain ⟨collected, noted'⟩ := noted.retryFrom live numbers own_le since below
  obtain ⟨⟨⟨next, heap, regs, kept, alternatives, location⟩, all, bar, rule⟩, notes⟩ := m
  obtain rfl : alternatives = e :: older := live
  obtain rfl : all = own :: owns := numbers
  obtain rfl : mapped Prod.fst H = heap := same
  refine .step (fun _ => none) (fun free => (free trivial).elim) (.collect collected noted'
    (undoneTo_map ..) (fun j v reach c found mark c' found' => ?_) run)
  have lt := below j v reach
  -- Each reader finds the same as after the other retry.
  refine Option.some.inj (found.symm.trans (Eq.trans (congrArg₂ Option.getD ?_ ?_) found')) ▸ mark
  · exact (givenBack_layersOf (live := older) (fun _ _ _ =>
      noted.takenBack_kept (p := (e, own)) (.head _) own_le lt) j _ owns rfl).symm
  · refine (undoneTo_store ..).trans (Eq.trans (congrArg (Option.getD · _) ?_)
      (undoneTo_store ..).symm)
    exact (dlookup_selected_congr fun _ => takenBack_from since lt).symm

end Collector

end Mettapedia.Machines.AssignableArguments
