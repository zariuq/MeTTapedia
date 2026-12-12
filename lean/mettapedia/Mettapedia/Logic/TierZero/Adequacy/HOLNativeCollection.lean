module

meta import MeTTailCore.Tools.ReprMatchers
public import Std

/-! Release of public HOL handles. A row stores the beginning of its ordered
input segment in one shared buffer. Public IDs start at one. The sweep reads
old segment boundaries from left to right, copies marked segments to the write
cursor, and leaves a vacant row at each retired ID. `movePorts` models memmove
with an immutable read of the source range, including overlapping moves. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection

universe u
variable {α : Type u}

structure Row (α : Type u) where
  payload : Option α
  start : Nat
derive_exposed_repr _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Row
deriving instance DecidableEq for _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Row

structure Table (α : Type u) where
  rows : List (Row α)
  ports : List Nat
derive_exposed_repr _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Table
deriving instance DecidableEq for _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Table

structure Cell (α : Type u) where
  payload : Option α
  parents : List Nat
derive_exposed_repr _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Cell
deriving instance DecidableEq for _root_.Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.Cell

/-- The row after the current one supplies its end. At the final row the
original total number of ports supplies the end. -/
def boundary (total : Nat) : List (Row α) → Nat
  | [] => total
  | next :: _ => next.start

/-- Explicit bounds on physical rows, independent of any logical encoding. -/
def Framed (total cursor : Nat) : List (Row α) → Prop
  | [] => cursor = total
  | row :: rest => row.start = cursor ∧ cursor ≤ boundary total rest ∧
      Framed total (boundary total rest) rest

def Table.WellFramed (t : Table α) : Prop := Framed t.ports.length 0 t.rows

def orderedPorts (cells : List (Cell α)) := cells.flatMap Cell.parents

def encode (cursor : Nat) : List (Cell α) → List (Row α)
  | [] => []
  | c :: cs => ⟨c.payload, cursor⟩ :: encode (cursor + c.parents.length) cs

/-- A reference view reads each physical segment in order, preserving repeated entries. -/
def decode (total : Nat) : List (Row α) → List Nat → List (Cell α)
  | [], _ => []
  | r :: rs, remaining =>
    let width := boundary total rs - r.start
    ⟨r.payload, remaining.take width⟩ :: decode total rs (remaining.drop width)

def Table.cells (t : Table α) := decode t.ports.length t.rows t.ports

private theorem boundary_encode (cursor : Nat) (cs : List (Cell α)) :
    boundary (cursor + (orderedPorts cs).length) (encode cursor cs) = cursor := by
  cases cs <;> simp [encode, boundary, orderedPorts]

private theorem framed_le {total cursor : Nat} {rs : List (Row α)} (h : Framed total cursor rs) : cursor ≤ total := by
  induction rs generalizing cursor with
  | nil => exact Nat.le_of_eq h
  | cons r rs ih => exact Nat.le_trans h.2.1 (ih h.2.2)

private theorem reconstruct {total cursor : Nat} {rs : List (Row α)} (hf : Framed total cursor rs)
    (ps : List Nat) (limit : cursor + ps.length = total) :
    encode cursor (decode total rs ps) = rs ∧ orderedPorts (decode total rs ps) = ps := by
  induction rs generalizing cursor ps with
  | nil =>
    have hp : ps.length = 0 := by change cursor = total at hf; omega
    obtain rfl : ps = [] := List.length_eq_zero_iff.mp hp
    simp [decode, encode, orderedPorts]
  | cons r rs ih =>
    obtain ⟨start, bound, rest⟩ := hf
    let width := boundary total rs - cursor
    have stopBound := framed_le rest
    have fits : width ≤ ps.length := by dsimp [width]; omega
    have taken : (ps.take width).length = width := by simp [Nat.min_eq_left fits]
    have next : cursor + width = boundary total rs := by dsimp [width]; omega
    have suffix : boundary total rs + (ps.drop width).length = total := by simp; omega
    obtain ⟨rows, ports⟩ := ih rest (ps.drop width) suffix
    simp only [decode, start, ← show width = boundary total rs - cursor from rfl, encode,
      taken, next, rows]
    exact ⟨by cases r; simp_all, by change _ ++ orderedPorts _ = _; rw [ports, List.take_append_drop]⟩

private theorem decode_encode (cursor : Nat) (cs : List (Cell α)) :
    decode (cursor + (orderedPorts cs).length) (encode cursor cs) (orderedPorts cs) = cs := by
  induction cs generalizing cursor with
  | nil => rfl
  | cons c cs ih =>
    have len : cursor + (orderedPorts (c :: cs)).length =
        (cursor + c.parents.length) + (orderedPorts cs).length := by simp [orderedPorts, Nat.add_assoc]
    rw [len]
    simp only [encode, decode, boundary_encode, Nat.add_sub_cancel_left,
      show orderedPorts (c :: cs) = c.parents ++ orderedPorts cs from rfl,
      List.take_append_length, List.drop_append_length, ih]

def movePorts (buf : List Nat) (src dst width : Nat) : List Nat :=
  buf.take dst ++ (buf.drop src).take width ++ buf.drop (dst + width)

/-- The source may overlap the destination. The unread tail remains intact and
there are exactly as many unused words between the cursors as before. -/
theorem movePorts_segment (written gap chunk tail : List Nat) :
    let buf := written ++ (gap ++ (chunk ++ tail))
    let hole := (gap ++ chunk).drop chunk.length
    movePorts buf (written.length + gap.length) written.length chunk.length =
      (written ++ chunk) ++ (hole ++ tail) ∧ hole.length = gap.length := by
  dsimp only
  have dropHole : (gap ++ chunk ++ tail).drop chunk.length =
      (gap ++ chunk).drop chunk.length ++ tail := by
    apply List.drop_append_of_le_length
    simp
  simp only [movePorts, List.take_append_length, List.drop_length_add_append,
    List.drop_append_length, List.length_append, List.length_drop, List.take_append_length]
  rw [← List.append_assoc gap chunk tail, dropHole]
  exact ⟨by simp [List.append_assoc], by omega⟩

/-- Functional array update for the C sweep. The total is the original length
and the native physical buffer remains at this length until the final trim. -/
def sweepRows (mark : Nat → Bool) (total : Nat) (id write : Nat) : List (Row α) → List Nat → Table α
  | [], buf => ⟨[], buf.take write⟩
  | r :: rs, buf =>
    let width := boundary total rs - r.start
    let kept := mark id
    let next := if kept then write + width else write
    let buf' := if kept then movePorts buf r.start write width else buf
    let out := sweepRows mark total (id + 1) next rs buf'
    ⟨⟨if kept then r.payload else none, write⟩ :: out.rows, out.ports⟩

def collect (mark : Nat → Bool) (t : Table α) := sweepRows mark t.ports.length 1 0 t.rows t.ports

def retain (mark : Nat → Bool) (id : Nat) : List (Cell α) → List (Cell α)
  | [] => []
  | c :: cs => (if mark id then c else ⟨none, []⟩) :: retain mark (id + 1) cs

private theorem sweep_encoded (mark : Nat → Bool) (id : Nat) (cs : List (Cell α))
    (written gap : List Nat) :
    let read := written.length + gap.length
    sweepRows mark (read + (orderedPorts cs).length) id written.length (encode read cs)
      (written ++ (gap ++ orderedPorts cs)) =
      ⟨encode written.length (retain mark id cs), written ++ orderedPorts (retain mark id cs)⟩ := by
  dsimp only
  induction cs generalizing id written gap with
  | nil => simp [sweepRows, encode, retain, orderedPorts]
  | cons c cs ih =>
    let read := written.length + gap.length
    let stop := read + c.parents.length
    let total := stop + (orderedPorts cs).length
    have bound : boundary total (encode stop cs) = stop := boundary_encode stop cs
    have width : stop - read = c.parents.length := Nat.add_sub_cancel_left ..
    have total_eq : read + (orderedPorts (c :: cs)).length = total := by
      simp [total, stop, orderedPorts, Nat.add_assoc]
    change sweepRows mark (read + (orderedPorts (c :: cs)).length) id written.length
      (encode read (c :: cs)) (written ++ (gap ++ (c.parents ++ orderedPorts cs))) = _
    rw [total_eq]
    simp only [encode, sweepRows, ← show stop = read + c.parents.length from rfl, bound, width]
    cases marked : mark id with
    | false =>
      have recur := ih (id+1) written (gap ++ c.parents)
      have cursor_eq : written.length + (gap ++ c.parents).length = stop := by
        simp [stop, read, Nat.add_assoc]
      simp only [cursor_eq, ← show total = stop + (orderedPorts cs).length from rfl, List.append_assoc] at recur
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [recur]
      simp [retain, marked, encode, orderedPorts]
    | true =>
      let hole := (gap ++ c.parents).drop c.parents.length
      obtain ⟨moved, hlen⟩ := movePorts_segment written gap c.parents (orderedPorts cs)
      have recur := ih (id+1) (written ++ c.parents) hole
      have cursor_eq : (written ++ c.parents).length + hole.length = stop := by
        change _ + ((gap ++ c.parents).drop c.parents.length).length = _
        rw [hlen, List.length_append]
        dsimp [stop, read]; omega
      rw [cursor_eq] at recur
      change sweepRows mark total _ _ (encode stop cs) _ = _ at recur
      simp only [List.length_append] at recur
      change movePorts _ read written.length c.parents.length = (written ++ c.parents) ++ (hole ++ _) at moved
      simp only [↓reduceIte]
      rw [moved, recur]
      simp [retain, marked, encode, orderedPorts, List.append_assoc]

/-- The operational moving-buffer sweep refines the observation on each cell.
The output port vector contains exactly the marked input segments in row order. -/
theorem sweep_refines (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    collect mark t = ⟨encode 0 (retain mark 1 t.cells), orderedPorts (retain mark 1 t.cells)⟩ := by
  obtain ⟨rows, ports⟩ := reconstruct hf t.ports (Nat.zero_add _)
  change encode 0 t.cells = t.rows at rows
  change orderedPorts t.cells = t.ports at ports
  have run := sweep_encoded mark 1 t.cells [] []
  simpa only [collect, List.length_nil, Nat.add_zero, Nat.zero_add, List.nil_append, rows, ports] using run

def Cell.observation (c : Cell α) : Option (α × List Nat) :=
  c.payload.map (fun p => (p, c.parents))

/-- Read the actual table using adjacent offsets in the original shared buffer. -/
def readIndex (buf : List Nat) : List (Row α) → Nat → Option (α × List Nat)
  | [], _ => none
  | r :: rs, 0 => r.payload.map (fun p => (p, (buf.drop r.start).take (boundary buf.length rs - r.start)))
  | _ :: rs, i+1 => readIndex buf rs i

def Table.resolve (t : Table α) : Nat → Option (α × List Nat)
  | 0 => none
  | id+1 => readIndex t.ports t.rows id

private theorem read_encoded (cs : List (Cell α)) (written : List Nat) (i : Nat) :
    readIndex (written ++ orderedPorts cs) (encode written.length cs) i =
      cs[i]?.bind Cell.observation := by
  induction cs generalizing written i with
  | nil => simp [readIndex, encode]
  | cons c cs ih =>
    have port_cons : orderedPorts (c :: cs) = c.parents ++ orderedPorts cs := rfl
    cases i with
    | zero =>
      rw [port_cons]
      simp only [encode, readIndex, List.length_append, ← Nat.add_assoc, boundary_encode,
        List.drop_append_length, Nat.add_sub_cancel_left, List.take_append_length,
        List.getElem?_cons_zero, Option.bind_some, Cell.observation]
    | succ i =>
      rw [port_cons]
      simpa only [encode, readIndex, List.getElem?_cons_succ, List.length_append, List.append_assoc]
        using ih (written ++ c.parents) i

private theorem read_cells (t : Table α) (hf : t.WellFramed) (i : Nat) :
    t.resolve (i+1) = t.cells[i]?.bind Cell.observation := by
  obtain ⟨rows, ports⟩ := reconstruct hf t.ports (Nat.zero_add _)
  change encode 0 t.cells = t.rows at rows
  change orderedPorts t.cells = t.ports at ports
  simpa only [Table.resolve, List.nil_append, List.length_nil, rows, ports] using read_encoded t.cells [] i

private theorem read_retain (mark : Nat → Bool) (start i : Nat) (cs : List (Cell α)) :
    (retain mark start cs)[i]?.bind Cell.observation =
      if mark (start+i) then cs[i]?.bind Cell.observation else none := by
  induction cs generalizing start i with
  | nil => simp [retain]
  | cons c cs ih =>
    cases i with
    | zero => cases h : mark start <;> simp [h, retain, Cell.observation]
    | succ i => simpa [retain, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start+1) i

/-- The survivor's public ID, payload, and every ordered input occurrence are
unchanged. All discarded and previously vacant IDs refuse, including zero. -/
theorem resolve_collect (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) (id : Nat) :
    (collect mark t).resolve id = if mark id then t.resolve id else none := by
  cases id with
  | zero => simp [Table.resolve]
  | succ i =>
    rw [sweep_refines mark t hf, read_cells t hf i]
    simpa only [List.nil_append, List.length_nil, Table.resolve, read_retain, Nat.add_comm 1 i] using
      read_encoded (retain mark 1 t.cells) [] i

private theorem framed_encode (cursor : Nat) (cs : List (Cell α)) :
    Framed (cursor + (orderedPorts cs).length) cursor (encode cursor cs) := by
  induction cs generalizing cursor with
  | nil => simp [Framed, encode, orderedPorts]
  | cons c cs ih =>
    have len : cursor + (orderedPorts (c :: cs)).length =
        (cursor + c.parents.length) + (orderedPorts cs).length := by simp [orderedPorts, Nat.add_assoc]
    rw [len]
    simp [encode, Framed, boundary_encode, ih]

theorem wellFramed_collect (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    (collect mark t).WellFramed := by
  rw [sweep_refines mark t hf]
  simpa only [Table.WellFramed, Nat.zero_add] using framed_encode 0 (retain mark 1 t.cells)

@[simp] private theorem length_encode (cursor : Nat) (cs : List (Cell α)) :
    (encode cursor cs).length = cs.length := by
  induction cs generalizing cursor <;> simp [encode, *]

@[simp] private theorem length_retain (mark : Nat → Bool) (start : Nat) (cs : List (Cell α)) :
    (retain mark start cs).length = cs.length := by
  induction cs generalizing start <;> simp [retain, *]

/-- No retired number becomes the number of a future issuance. The next unused
row at `rows.length + 1` is the same before and after collection. -/
theorem frontier_collect (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    (collect mark t).rows.length = t.rows.length := by
  obtain ⟨rows, _⟩ := reconstruct hf t.ports (Nat.zero_add _)
  change encode 0 t.cells = t.rows at rows
  rw [sweep_refines mark t hf]
  simpa using congrArg List.length rows

/-- The selected segments of the old buffer in physical row order. -/
def selectedPorts (mark : Nat → Bool) (start : Nat) : List (Cell α) → List Nat
  | [] => []
  | c :: cs => (if mark start then c.parents else []) ++ selectedPorts mark (start+1) cs

private theorem retained_ports (mark : Nat → Bool) (start : Nat) (cs : List (Cell α)) :
    orderedPorts (retain mark start cs) = selectedPorts mark start cs := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    cases h : mark start <;> simp only [retain, h, ↓reduceIte, Bool.false_eq_true, selectedPorts,
      show ∀ (d : Cell α) ds, orderedPorts (d :: ds) = d.parents ++ orderedPorts ds from fun _ _ => rfl, ih]

theorem exact_port_buffer (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    (collect mark t).ports = selectedPorts mark 1 t.cells := by
  rw [sweep_refines mark t hf]; exact retained_ports ..

structure Roots where
  externalCount : Nat → Nat
  registers : List Nat
  frames : List (List Nat)

def Roots.contains (r : Roots) (id : Nat) : Prop :=
  0 < r.externalCount id ∨ id ∈ r.registers ∨ ∃ frame ∈ r.frames, id ∈ frame

/-- `syntaxRefs` exposes the reached syntax handles of a native payload (e.g. the
conclusion and hypotheses of a theorem). Native raw terms and the interning
map are responsible for computing these extra edges. -/
inductive Reachable (r : Roots) (t : Table α) (syntaxRefs : α → List Nat) : Nat → Prop where
  | root {id} : r.contains id → Reachable r t syntaxRefs id
  | parent {fromId p ps dst} : Reachable r t syntaxRefs fromId → t.resolve fromId = some (p, ps) →
      dst ∈ ps → Reachable r t syntaxRefs dst
  | term {fromId p ps dst} : Reachable r t syntaxRefs fromId → t.resolve fromId = some (p, ps) →
      dst ∈ syntaxRefs p → Reachable r t syntaxRefs dst

structure ClosedMark (mark : Nat → Bool) (r : Roots) (t : Table α) (syntaxRefs : α → List Nat) : Prop where
  root : ∀ {i}, r.contains i → mark i = true
  follow : ∀ {i p ps j}, mark i = true → t.resolve i = some (p, ps) →
    (j ∈ ps ∨ j ∈ syntaxRefs p) → mark j = true

theorem reachable_marked {mark : Nat → Bool} {r : Roots} {t : Table α} {syntaxRefs : α → List Nat}
    (closed : ClosedMark mark r t syntaxRefs) {id} (h : Reachable r t syntaxRefs id) : mark id = true := by
  induction h with
  | root hr => exact closed.root hr
  | parent _ get edge ih => exact closed.follow ih get (.inl edge)
  | term _ get edge ih => exact closed.follow ih get (.inr edge)

/-- Closed marking may retain extra entries. Every segment it actually drops
is unreachable from every external, register, and pending frame root. -/
theorem dropped_unreachable {mark : Nat → Bool} {r : Roots} {t : Table α} {syntaxRefs : α → List Nat}
    (closed : ClosedMark mark r t syntaxRefs) {id} (dead : mark id = false) : ¬ Reachable r t syntaxRefs id := by
  intro h; exact Bool.false_ne_true (dead.symm.trans (reachable_marked closed h))

theorem resolve_reachable {mark : Nat → Bool} {r : Roots} {t : Table α} {syntaxRefs : α → List Nat}
    (hf : t.WellFramed) (closed : ClosedMark mark r t syntaxRefs) {id} (h : Reachable r t syntaxRefs id) :
    (collect mark t).resolve id = t.resolve id := by simp [resolve_collect mark t hf, reachable_marked closed h]

/-- The sweep both preserves and reflects complete paths of public dependencies. -/
theorem reachability_iff {mark : Nat → Bool} {r : Roots} {t : Table α} {syntaxRefs : α → List Nat}
    (hf : t.WellFramed) (closed : ClosedMark mark r t syntaxRefs) {id} :
    Reachable r (collect mark t) syntaxRefs id ↔ Reachable r t syntaxRefs id := by
  constructor
  · intro h
    induction h with
    | root hr => exact .root hr
    | parent _ get edge ih => exact .parent ih ((resolve_reachable hf closed ih).symm.trans get) edge
    | term _ get edge ih => exact .term ih ((resolve_reachable hf closed ih).symm.trans get) edge
  · intro h
    induction h with
    | root hr => exact .root hr
    | parent hr get edge ih => exact .parent ih ((resolve_reachable hf closed hr).trans get) edge
    | term hr get edge ih => exact .term ih ((resolve_reachable hf closed hr).trans get) edge

private theorem partition_lengths (mark : Nat → Bool) (start : Nat) (cs : List (Cell α)) :
    (selectedPorts mark start cs).length + (selectedPorts (fun i => !(mark i)) start cs).length =
      (orderedPorts cs).length := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (start+1)
    cases h : mark start <;>
      simp only [selectedPorts, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_nil, show orderedPorts (c :: cs) = c.parents ++ orderedPorts cs from rfl] <;> omega

/-- The native removed-port counter counts every dropped occurrence exactly once. -/
theorem port_count_reclaimed (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    t.ports.length - (collect mark t).ports.length = (selectedPorts (fun i => !(mark i)) 1 t.cells).length := by
  obtain ⟨_, ports⟩ := reconstruct hf t.ports (Nat.zero_add _)
  change orderedPorts t.cells = t.ports at ports
  have count := partition_lengths mark 1 t.cells
  rw [ports] at count
  rw [exact_port_buffer mark t hf]; omega

theorem cells_collect (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    (collect mark t).cells = retain mark 1 t.cells := by
  rw [sweep_refines mark t hf]
  simpa only [Table.cells, Nat.zero_add] using decode_encode 0 (retain mark 1 t.cells)

private theorem retain_idempotent (mark : Nat → Bool) (start : Nat) (cs : List (Cell α)) :
    retain mark start (retain mark start cs) = retain mark start cs := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih => cases h : mark start <;> simp [retain, h, ih]

theorem collect_idempotent (mark : Nat → Bool) (t : Table α) (hf : t.WellFramed) :
    collect mark (collect mark t) = collect mark t := by
  rw [sweep_refines mark _ (wellFramed_collect mark t hf), cells_collect mark t hf, retain_idempotent,
    sweep_refines mark t hf]

/-- The nonzero object IDs and 1/2/3 public row tags accepted by native lookup. -/
inductive HandleSort where | ty | term | thm deriving DecidableEq

def HandleSort.code : HandleSort → UInt32 | .ty => 1 | .term => 2 | .thm => 3

structure Payload where
  sort : HandleSort
  operation : UInt8
  object : UInt32
  nonzero : object ≠ 0

/-- SysV `live_get` observation at the level of typed public rows. -/
def objectAt (t : Table Payload) (id : Nat) (expected : UInt32) : UInt32 :=
  match t.resolve id with
  | none => 0
  | some (p, _) => if p.sort.code = expected then p.object else 0

theorem objectAt_collect (mark : Nat → Bool) (t : Table Payload) (hf : t.WellFramed) (id : Nat) (sort : UInt32) :
    objectAt (collect mark t) id sort = if mark id then objectAt t id sort else 0 := by
  simp only [objectAt, resolve_collect mark t hf]
  cases mark id <;> rfl

namespace Controls

/-- ID 2 owns one discarded port. ID 3 moves its three repeated citations one
position left, overlapping the source. ID 6 is an existing tombstone. ID 7 is
reachable via syntax. The final two occupied rows form a disconnected cycle. -/
def original : Table Nat :=
  ⟨[⟨some 1,0⟩, ⟨some 2,0⟩, ⟨some 3,1⟩, ⟨some 4,4⟩, ⟨some 5,5⟩, ⟨none,7⟩, ⟨some 7,7⟩, ⟨some 8,7⟩, ⟨some 9,8⟩], [1,1,1,1,3,3,1,9,8]⟩

def roots : Roots := ⟨fun i => if i = 3 then 2 else 0, [4], [[], [5], []]⟩
def syntaxRefs (p : Nat) : List Nat := if p = 3 then [7] else []
def mark (id : Nat) := decide (id ∈ [1,3,4,5,7])

example : original.WellFramed := by simp [original, Table.WellFramed, Framed, boundary]
example : ¬ (Table.mk [⟨some 1,0⟩, ⟨some 2,3⟩, ⟨some 3,1⟩] [1,2,3]).WellFramed := by simp [Table.WellFramed, Framed, boundary]

theorem original_mark_closed : ClosedMark mark roots original syntaxRefs := by
  constructor
  · intro i h
    rcases h with pos | reg | ⟨f, hf, member⟩
    · by_cases eq : i = 3 <;> simp [roots, mark, eq] at *
    · simp [roots] at reg; subst i; decide
    · simp [roots] at hf; rcases hf with rfl | rfl | rfl <;> simp at member
      subst i; decide
  · intro i p ps j hi get edge
    simp [mark] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [original, Table.resolve, readIndex, boundary] at get <;>
      rcases get with ⟨rfl, rfl⟩ <;>
      simp [syntaxRefs] at edge <;> simp_all [mark] <;> omega

example : Reachable roots original syntaxRefs 7 :=
  .term (p := 3) (ps := [1,1,1]) (.root (id := 3) (.inl (by decide))) (by decide) (by decide)

example : ¬ Reachable roots original syntaxRefs 8 := dropped_unreachable original_mark_closed (by decide)
example : ¬ Reachable roots original syntaxRefs 9 := dropped_unreachable original_mark_closed (by decide)

example : (collect mark original).ports = [1,1,1,3,3,1] := by decide
example : (collect mark original).resolve 3 = some (3,[1,1,1]) := by decide
example : (collect mark original).resolve 4 = some (4,[3]) ∧ (collect mark original).resolve 5 = some (5,[3,1]) := by decide
example : (collect mark original).resolve 7 = some (7,[]) := by decide
example : original.resolve 2 = some (2,[1]) ∧ (collect mark original).resolve 2 = none ∧
          (collect mark original).resolve 6 = none ∧ (collect mark original).resolve 0 = none ∧
          (collect mark original).resolve 10 = none := by decide
example : original.ports.length - (collect mark original).ports.length = 3 := by decide
example : (collect mark original).rows.length = 9 := by decide

/-- Omitting the syntax edge would lose an accessible handle. -/
example : ¬ ClosedMark (fun i => mark i && decide (i ≠ 7)) roots original syntaxRefs := by
  intro h
  have reached : Reachable roots original syntaxRefs 7 :=
    .term (p := 3) (ps := [1,1,1]) (.root (id := 3) (.inl (by decide))) (by decide) (by decide)
  exact Bool.false_ne_true (reachable_marked h reached)

end Controls

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection
