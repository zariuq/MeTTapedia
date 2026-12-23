module

public import Mettapedia.Tools.Formats.Micromath.Files
public import Mettapedia.Languages.Micromath.Setup
public import Std.Data.HashSet.Basic

/-!
# Replaying a Micromath proof with one slot per result

`replay` executes the kernel instructions of a proof on a dump, exactly as the
checker does, but writes each result to its own new slot. Every fact the
proof establishes stays available afterwards, which a continuation of the
proof needs: it cites the laws a library proof established, by slot. The
renaming of destinations changes no conclusion.

The result is the kernel state as `Setup.Base`: the facts by slot, an index
from claims to slots, and the definition of each defined symbol (the dump's
first definitions, then each `DEFINE`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Micromath.StreamReplay

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Flatten
open Mettapedia.Tools.Formats.Micromath

/-- A proof replayed with one slot per result. -/
structure Replayed where
  /-- The dump's facts, one dummy slot, then the results in order. -/
  slots : Array Claim
  /-- The last allocated symbol. -/
  frontier : Nat
  /-- The proof with renamed slots. -/
  ops : Array Instr
  /-- The slot of the definition of each defined symbol. -/
  defs : Std.HashMap Nat Nat
  /-- The slot of the last result. -/
  last : Option Nat

/-- The first definitions of a dump: a fact `s = f(x,y)` with `s` newer than its parts. -/
def dumpDefs (ths : Array Claim) : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  for h : i in [0:ths.size] do
    let c := ths[i]
    if c.out > 1 && c.out > c.f && c.out > c.x && c.out > c.y && !m.contains c.out then
      m := m.insert c.out i
  return m

/-- The zero tuple, the content of a slot never written. -/
def dummy : Claim := ⟨0, 0, 0, 0⟩

/-- The state of a replay. -/
structure RState where
  /-- The dump's facts, one dummy slot, then the results so far. -/
  slots : Array Claim
  /-- The new slot of each destination of the original proof. -/
  cur : Std.HashMap Nat Nat
  frontier : Nat
  /-- The proof so far, with renamed slots. -/
  ops : Array Instr
  defs : Std.HashMap Nat Nat
  last : Option Nat

/-- Where the original slot `s` now is: its last renamed destination, or the
dump's slot (the dummy slot for one past the dump). -/
def RState.read (n : Nat) (r : RState) (s : Nat) : Nat := r.cur[s]?.getD (if s < n then s else n)

/-- The claim the original slot `s` holds. -/
def RState.fact (n : Nat) (r : RState) (s : Nat) : Claim := r.slots[r.read n s]?.getD dummy

/-- Record a result in the next slot. The slot number is read before the append: reading it
afterwards would keep the old array alive, and every append would copy the whole array. -/
def RState.push (r : RState) (d : Nat) (c : Claim) (o : Op) : RState :=
  let slot := r.slots.size
  { r with slots := r.slots.push c, cur := r.cur.insert d slot, ops := r.ops.push (.op o),
           last := some slot }

/-- One instruction, checked as the kernel checks it; `n` is the dump's size. -/
def replayStep (n : Nat) (r : RState) : Instr → Except String RState
  | .opaque s =>
    if s = r.frontier + 1 then .ok { r with frontier := s, ops := r.ops.push (.opaque s) }
    else .error s!"OPAQUE allocates {s}, expected {r.frontier + 1}"
  | .op (.define s f x y d) =>
    if s = r.frontier + 1 then
      if f ≤ r.frontier ∧ x ≤ r.frontier ∧ y ≤ r.frontier then
        let slot := r.slots.size
        .ok ({ r with frontier := s, defs := r.defs.insert s slot }.push d ⟨s, f, x, y⟩
          (.define s f x y slot))
      else .error "DEFINE uses an unallocated symbol"
    else .error s!"DEFINE allocates {s}, expected {r.frontier + 1}"
  | .op (.proj1 x y d) => .ok (r.push d ⟨x, 0, x, y⟩ (.proj1 x y r.slots.size))
  | .op (.proj2 x y d) => .ok (r.push d ⟨y, 1, x, y⟩ (.proj2 x y r.slots.size))
  | .op (.refl a d) => .ok (r.push d ⟨a, a, 0, 1⟩ (.refl a r.slots.size))
  | .op (.sub1 i j k l d) =>
    match substitute1? (r.fact n i) (r.fact n j) (r.fact n k) (r.fact n l) with
    | some c => .ok (r.push d c (.sub1 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size))
    | none => .error "SUB1 guard fails"
  | .op (.sub2 i j k l d) =>
    match substitute2? (r.fact n i) (r.fact n j) (r.fact n k) (r.fact n l) with
    | some c => .ok (r.push d c (.sub2 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size))
    | none => .error "SUB2 guard fails"

/-- The replay state before the first instruction. -/
def RState.start (dump : Dump) : RState :=
  ⟨dump.theorems.push dummy, {}, dump.lastConst, #[], dumpDefs dump.theorems, none⟩

/-- The replay state after a proof. -/
def replayState (dump : Dump) (prog : Array Instr) : Except String RState :=
  prog.foldlM (replayStep dump.theorems.size) (RState.start dump)

/-- Replay a proof on a dump. Every instruction is checked as the kernel checks it. -/
def replay (dump : Dump) (prog : Array Instr) : Except String Replayed := do
  let r ← replayState dump prog
  return ⟨r.slots, r.frontier, r.ops, r.defs, r.last⟩

/-- The replayed state as starting facts for further derivations. -/
def Replayed.base (r : Replayed) : Setup.Base := Id.run do
  let mut index : Std.HashMap (Nat × Nat × Nat × Nat) Nat := {}
  for h : i in [0:r.slots.size] do
    let c := r.slots[i]
    let k := (c.out, c.f, c.x, c.y)
    if !index.contains k then index := index.insert k i
  return ⟨r.slots, index, r.defs⟩

/-- Names of composite terms, from the definitions of the state. -/
def Replayed.names (r : Replayed) : Std.HashMap (Nat × Nat × Nat) Nat := Id.run do
  let mut m : Std.HashMap (Nat × Nat × Nat) Nat := {}
  let mut order : Array (Nat × Nat) := #[]
  for (s, i) in r.defs do order := order.push (i, s)
  for (i, s) in order.qsort (fun a b => a.1 < b.1) do
    if let some c := r.slots[i]? then
      if !m.contains (c.f, c.x, c.y) then m := m.insert (c.f, c.x, c.y) s
  return m

/-! ## Keeping only what the last fact depends on -/

/-- The slot an instruction writes. -/
def instrDest : Instr → Option Nat
  | .opaque _ => none
  | .op (.define _ _ _ _ d) | .op (.proj1 _ _ d) | .op (.proj2 _ _ d) | .op (.refl _ d)
  | .op (.sub1 _ _ _ _ d) | .op (.sub2 _ _ _ _ d) => some d

/-- The symbols an instruction mentions as operands, and the slots it reads. -/
def instrUses : Instr → List Nat × List Nat
  | .opaque _ => ([], [])
  | .op (.define _ f x y _) => ([f, x, y], [])
  | .op (.proj1 x y _) | .op (.proj2 x y _) => ([x, y], [])
  | .op (.refl a _) => ([a], [])
  | .op (.sub1 i j k l _) | .op (.sub2 i j k l _) => ([], [i, j, k, l])

/-- The symbol an instruction allocates. -/
def instrAlloc : Instr → Option Nat
  | .opaque s | .op (.define s _ _ _ _) => some s
  | .op _ => none

/-- The symbols an instruction needs allocated: its operands, and the symbols
of the fact it writes. -/
def instrSyms (slots : Array Claim) (ins : Instr) : List Nat :=
  (instrUses ins).1 ++ match instrDest ins with
    | some d => match slots[d]? with
      | some c => [c.out, c.f, c.x, c.y]
      | none => []
    | none => []

/-- Record instruction `i` as the writer of the slot it writes. -/
def noteWriter (ops : Array Instr) (m : Std.HashMap Nat Nat) (i : Nat) : Std.HashMap Nat Nat :=
  match instrDest ops[i]! with
  | some d => m.insert d i
  | none => m

/-- The writer of each slot. -/
def writers (ops : Array Instr) : Std.HashMap Nat Nat := (List.range ops.size).foldl (noteWriter ops) {}

/-- Mark the writer of slot `src` as needed. -/
def markWriter (writer : Std.HashMap Nat Nat) (need : Std.HashSet Nat) (src : Nat) : Std.HashSet Nat :=
  match writer[src]? with
  | some j => need.insert j
  | none => need

/-- Insert the elements of a list. -/
def insertAll (S : Std.HashSet Nat) (l : List Nat) : Std.HashSet Nat := l.foldl (fun S s => S.insert s) S

/-- One step of the backward pass over slots: a needed instruction needs the
writers of the slots it reads and the symbols it mentions. -/
def liveSlotStep (ops : Array Instr) (slots : Array Claim) (writer : Std.HashMap Nat Nat) (i : Nat)
    (st : Std.HashSet Nat × Std.HashSet Nat) : Std.HashSet Nat × Std.HashSet Nat :=
  if i ∈ st.1 then ((instrUses ops[i]!).2.foldl (markWriter writer) st.1, insertAll st.2 (instrSyms slots ops[i]!))
  else st

/-- One step of the backward pass over symbols: the allocation of a needed
symbol is needed, with the symbols its definition uses. -/
def liveSymStep (ops : Array Instr) (j : Nat) (st : Std.HashSet Nat × Std.HashSet Nat) :
    Std.HashSet Nat × Std.HashSet Nat :=
  match instrAlloc ops[j]! with
  | some s =>
    if s ∈ st.2 then (st.1.insert j, insertAll st.2 (instrUses ops[j]!).1)
    else st
  | none => st

/-- The instructions the result of instruction `last` depends on. -/
def needed (ops : Array Instr) (slots : Array Claim) (last : Nat) : Std.HashSet Nat :=
  let a := (List.range ops.size).foldr (liveSlotStep ops slots (writers ops)) ({last}, {})
  ((List.range ops.size).foldr (liveSymStep ops) a).1

/-- One step of the forward renumbering: a kept allocation takes the next symbol. -/
def renumberStep (ops : Array Instr) (need : Std.HashSet Nat) (st : Nat × Std.HashMap Nat Nat) (i : Nat) :
    Nat × Std.HashMap Nat Nat :=
  if i ∈ need then
    match instrAlloc ops[i]! with
    | some s => (st.1 + 1, st.2.insert s (st.1 + 1))
    | none => st
  else st

/-- The new symbol of each kept allocation. -/
def renumber (ops : Array Instr) (need : Std.HashSet Nat) (start : Nat) : Std.HashMap Nat Nat :=
  ((List.range ops.size).foldl (renumberStep ops need) (start, {})).2

/-- An instruction with its symbols renamed; slots are unchanged. -/
def Instr.rename (σ : Nat → Nat) : Instr → Instr
  | .opaque s => .opaque (σ s)
  | .op (.define s f x y d) => .op (.define (σ s) (σ f) (σ x) (σ y) d)
  | .op (.proj1 x y d) => .op (.proj1 (σ x) (σ y) d)
  | .op (.proj2 x y d) => .op (.proj2 (σ x) (σ y) d)
  | .op (.refl a d) => .op (.refl (σ a) d)
  | .op (.sub1 a b c e d) => .op (.sub1 a b c e d)
  | .op (.sub2 a b c e d) => .op (.sub2 a b c e d)

/-- Keep the instructions that the last result depends on, in order, and number
the kept allocations consecutively. -/
def slice (dump : Dump) (ops : Array Instr) (slots : Array Claim) : Except String (Array Instr) := do
  let some last := (List.range ops.size).reverse.find? fun i => (instrDest ops[i]!).isSome
    | throw "nothing to slice"
  let need := needed ops slots last
  let rename := renumber ops need dump.lastConst
  return ((List.range ops.size).filterMap fun i =>
    if i ∈ need then some (Instr.rename (fun s => rename[s]?.getD s) ops[i]!) else none).toArray

/-- The dump's facts, its truth and its challenge mention only its constants,
which include `0` and `1`. -/
def dumpBounded (dump : Dump) : Bool :=
  decide (1 ≤ dump.lastConst) && decide (dump.truth ≤ dump.lastConst) && decide (dump.challenge ≤ dump.lastConst) &&
    dump.theorems.all fun c => decide (c.out ≤ dump.lastConst) && decide (c.f ≤ dump.lastConst) &&
      decide (c.x ≤ dump.lastConst) && decide (c.y ≤ dump.lastConst)

end Mettapedia.Validation.Micromath.StreamReplay
