module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAppend

/-!
# Prefix ownership in a backtracking equation arena

Deeper choices may overwrite the inactive suffix when
they return. The parent owns its previous prefix, not
every cell in the arena's capacity. Returning to that
prefix does not read, copy, or clear any suffix record.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeBacktrackArena

open _root_.X86Registers
open X86PlacedMemory (footprint)
open NativeEquationAppend (Bank Represents location Sources instructions)
open PackedEquations (Arena Node)
open NativeStores (Native)

variable {capacity : ℕ} {bank : Bank capacity}

def Suffix (bank : Bank capacity) (lower : ℕ) (bytes : Finset ℕ) : Prop :=
  ∀ byte ∈ bytes, ∃ (i : Fin capacity), lower ≤ i.val ∧
    ∃ field : Fin 3, byte ∈ footprint (location bank i field)

theorem Suffix.lower {older newer : ℕ} {bytes : Finset ℕ} (within : Suffix bank newer bytes) (before : older ≤ newer) :
    Suffix bank older bytes := by
  intro byte touched
  obtain ⟨i, later, field, location⟩ := within byte touched
  exact ⟨i, before.trans later, field, location⟩

theorem Suffix.union {first second : Finset ℕ} {lower : ℕ}
    (a : Suffix bank lower first) (b : Suffix bank lower second) : Suffix bank lower (first ∪ second) :=
  fun byte member => (Finset.mem_union.mp member).elim (a byte) (b byte)

private theorem write_member {pointer : Word} (moves : List (NativeStores.Write pointer)) {byte : ℕ}
    (member : byte ∈ NativeStores.written moves) : ∃ move ∈ moves, byte ∈ footprint move.cell.address := by
  induction moves with
    | nil => exact (Finset.notMem_empty byte member).elim
    | cons first rest ih =>
      rcases Finset.mem_union.mp member with here | later
      · exact ⟨first, List.mem_cons_self, here⟩
      · obtain ⟨move, used, hit⟩ := ih later
        exact ⟨move, List.mem_cons_of_mem _ used, hit⟩

theorem Suffix.cell (bank : Bank capacity) (index : Fin capacity) (registers : Sources) (node : Node) :
    Suffix bank index.val (NativeStores.written (instructions bank index registers node)) := by
  intro byte member
  obtain ⟨move, used, read⟩ := write_member _ member
  obtain ⟨field, _, rfl⟩ := List.mem_map.mp used
  exact ⟨index, Nat.le_refl _, field, read⟩

theorem Suffix.apart {lower : ℕ} {bytes : Finset ℕ} (within : Suffix bank lower bytes)
    (index : Fin capacity) (live : index.val < lower) (field : Fin 3) :
    Disjoint (footprint (location bank index field)) bytes := by
  apply Finset.disjoint_left.mpr
  intro byte read wrote
  obtain ⟨new, behind, column, placed⟩ := within byte wrote
  have different : index ≠ new := by
    intro same
    have atSame := congrArg Fin.val same
    omega
  exact Finset.disjoint_left.mp (NativeEquationAppend.separate bank (Or.inl different)) read placed

theorem kept {arena : Arena} {before after : Native} {regs : Finset Register} {localWrites otherWrites : Finset ℕ}
    (resident : Represents bank arena before)
    (frame : X86StateFrame.Frame regs (localWrites ∪ otherWrites) before after)
    (later : Suffix bank arena.size localWrites)
    (outside : ∀ i : Fin capacity, ∀ field : Fin 3, Disjoint (footprint (location bank i field)) otherWrites) :
    Represents bank arena after := by
  refine ⟨resident.1, ?_⟩
  intro index node selected field
  have live := (Array.getElem?_eq_some_iff.mp selected).1
  exact (resident.2 index node selected field).preserved frame
    (Finset.disjoint_union_right.mpr ⟨later.apart index live field, outside index field⟩)

def Extends (older newer : Arena) : Prop :=
  older.size ≤ newer.size ∧ ∀ i < older.size, older[i]? = newer[i]?

theorem Extends.refl (arena : Arena) : Extends arena arena := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.push (arena : Arena) (node : Node) : Extends arena (arena.push node) := by
  refine ⟨by simp, ?_⟩
  intro i live
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt live)]

theorem Extends.trans {first middle last : Arena} (left : Extends first middle) (right : Extends middle last) :
    Extends first last :=
  ⟨left.1.trans right.1, fun i live => (left.2 i live).trans (right.2 i (live.trans_le left.1))⟩

theorem Extends.read {T : Type*} {older newer : Arena} (prefixOf : Extends older newer)
    (codes : PackedOccurrences.Codes T) {root : Word} (within : root.toNat ≤ older.size) :
    PackedEquations.read codes newer root = PackedEquations.read codes older root := by
  have preserve (fuel position : ℕ) (live : position ≤ older.size) :
      PackedEquations.readAux codes newer fuel position = PackedEquations.readAux codes older fuel position := by
    induction fuel generalizing position with
    | zero => cases position <;> rfl
    | succ fuel ih =>
      cases position with
      | zero => rfl
      | succ i =>
        simp only [PackedEquations.readAux, ← prefixOf.2 i (by omega)]
        cases older[i]? with
        | none => rfl
        | some node =>
          by_cases descending : node.older.toNat < i + 1
          · simp only [if_pos descending, ih node.older.toNat (by omega)]
          · simp only [if_neg descending]
  exact preserve _ _ within

structure Branch (original : Arena) (firstTip : Word) (current : Arena) (tip : Word) : Prop where
  history : Extends original current
  newest : (current = original ∧ tip = firstTip) ∨
    (original.size < current.size ∧ tip = BitVec.ofNat 64 current.size)

theorem Branch.same (arena : Arena) (root : Word) : Branch arena root arena root :=
  ⟨Extends.refl _, Or.inl ⟨rfl, rfl⟩⟩

theorem Branch.push {original current : Arena} {firstTip tip : Word}
    (older : Branch original firstTip current tip) (node : Node) :
    Branch original firstTip (current.push node) (PackedEquations.next current) := by
  refine ⟨older.history.trans (Extends.push _ _), Or.inr ⟨?_, ?_⟩⟩
  · rw [Array.size_push]
    exact Nat.lt_succ_of_le older.history.1
  · rw [PackedEquations.next, Array.size_push]

theorem Branch.after_push {original current : Arena} {firstTip tip : Word} {node : Node}
    (below : Branch (original.push node) (PackedEquations.next original) current tip) :
    Branch original firstTip current tip := by
  refine ⟨(Extends.push _ _).trans below.history, Or.inr ⟨?_, ?_⟩⟩
  · have reaches := below.history.1
    rw [Array.size_push] at reaches
    omega
  · rcases below.newest with ⟨rfl, rfl⟩ | ⟨_, latest⟩
    · simp only [PackedEquations.next, Array.size_push]
    · exact latest

theorem Branch.tip_of_growth {original current : Arena} {firstTip tip : Word}
    (branch : Branch original firstTip current tip) (advanced : original.size < current.size) :
    tip = BitVec.ofNat 64 current.size := by
  rcases branch.newest with ⟨same, _⟩ | ⟨_, latest⟩
  · rw [same] at advanced
    exact (Nat.lt_irrefl _ advanced).elim
  · exact latest

theorem rewind {older newer : Arena} {native : Native} (longer : Extends older newer) (current : Represents bank newer native) :
    Represents bank older native :=
  ⟨longer.1.trans current.1, fun i node found field =>
    current.2 i node ((longer.2 i.val (Array.getElem?_eq_some_iff.mp found).1).symm.trans found) field⟩

namespace Examples

def first : Arena := #[⟨0, 1, 1⟩]
def left : Arena := first.push ⟨1, 2, 3⟩
def right : Arena := first.push ⟨1, 2, 4⟩

theorem siblings_share_the_parent_prefix : Extends first left ∧ Extends first right :=
  ⟨Extends.push _ _, Extends.push _ _⟩

theorem a_sibling_may_not_use_the_other_siblings_root :
    PackedEquations.readWords left 2 ≠ PackedEquations.readWords right 2 := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.NativeBacktrackArena
