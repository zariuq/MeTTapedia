module

/-!
# Code blocks: the layout of a concatenation

An emitted instruction sequence is a list of blocks, and installed code is a predicate `Code start bytes`: the bytes
are present from `start` on. When that predicate splits across an append, one theorem places every block at the total
length of the blocks before it (`block_of_flatten`). A placement record is then read off the list of blocks, and its
offsets are computed from the block lengths, instead of being proved block by block with one split per boundary.

When the predicate also glues (two adjacent present ranges make their append present), placement of every block is
equivalent to installation of the whole sequence (`placed_iff_flatten`).

* `Splits`, `Glues`: the two laws of a code predicate.
* `offset`: the start of block `i`, relative to the start of the sequence.
* `block_of_flatten`, `placed_of_flatten`, `flatten_of_placed`, `placed_iff_flatten`: the layout theorems.
* `Bytes`: the model of a memory read as a partial function; it splits and glues (`Bytes.splits`, `Bytes.glues`).
* Positive control: a seven-block sequence of lengths 3, 3, 4, 3, 4, 21 and 3 has its last block at 38.
* Negative control: a predicate that only constrains total length does not split, and the conclusion fails for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.CodeBlocks

section Laws

variable {α : Type} (Code : Nat → List α → Prop)

/-- The code predicate splits across an append: the first part is present at the start, the rest after it. -/
def Splits : Prop :=
  ∀ (start : Nat) (first later : List α), Code start (first ++ later) →
    Code start first ∧ Code (start + first.length) later

/-- The code predicate glues: a part present at the start and the rest present after it make their append present. -/
def Glues : Prop :=
  ∀ (start : Nat) (first later : List α), Code start first → Code (start + first.length) later →
    Code start (first ++ later)

/-- The offset of block `i`: the total length of the blocks before it. -/
def offset (blocks : List (List α)) (i : Nat) : Nat :=
  ((blocks.take i).map List.length).sum

@[simp] theorem offset_zero (blocks : List (List α)) : offset blocks 0 = 0 := by
  simp [offset]

@[simp] theorem offset_succ (block : List α) (blocks : List (List α)) (i : Nat) :
    offset (block :: blocks) (i + 1) = block.length + offset blocks i := by
  simp [offset]

/-- Every block of a list of blocks is present at its offset. -/
def Placed (start : Nat) (blocks : List (List α)) : Prop :=
  ∀ (i : Nat) (inside : i < blocks.length), Code (start + offset blocks i) blocks[i]

variable {Code}

/-- **Layout of a concatenation**: when the code predicate splits, installing the concatenation of a list of blocks
installs each block at the total length of the blocks before it. -/
theorem block_of_flatten (split : Splits Code) :
    ∀ {blocks : List (List α)} {start : Nat}, Code start blocks.flatten →
      ∀ (i : Nat) (inside : i < blocks.length), Code (start + offset blocks i) blocks[i]
  | [], _, _, i, inside => absurd inside (Nat.not_lt_zero i)
  | block :: rest, start, installed, 0, _ => by
      have parts := split start block rest.flatten (by simpa [List.flatten_cons] using installed)
      simpa using parts.1
  | block :: rest, start, installed, i + 1, inside => by
      have parts := split start block rest.flatten (by simpa [List.flatten_cons] using installed)
      have later := block_of_flatten split parts.2 i (by simpa using inside)
      simpa [Nat.add_assoc] using later

theorem placed_of_flatten (split : Splits Code) {blocks : List (List α)} {start : Nat}
    (installed : Code start blocks.flatten) : Placed Code start blocks :=
  block_of_flatten split installed

/-- Conversely, when the predicate glues, placing every block installs the concatenation. The empty sequence needs
the empty code present, which every reading of a range of no bytes gives. -/
theorem flatten_of_placed (glue : Glues Code) (empty : ∀ start, Code start []) :
    ∀ {blocks : List (List α)} {start : Nat}, Placed Code start blocks → Code start blocks.flatten
  | [], start, _ => by simpa using empty start
  | block :: rest, start, placed => by
      have first : Code start block := by
        have here := placed 0 (by simp)
        rwa [offset_zero, Nat.add_zero, List.getElem_cons_zero] at here
      have later : Code (start + block.length) rest.flatten := by
        apply flatten_of_placed glue empty
        intro i inside
        have here := placed (i + 1) (by simpa using inside)
        simpa [Nat.add_assoc] using here
      simpa [List.flatten_cons] using glue start block rest.flatten first later

theorem placed_iff_flatten (split : Splits Code) (glue : Glues Code) (empty : ∀ start, Code start [])
    {blocks : List (List α)} {start : Nat} :
    Placed Code start blocks ↔ Code start blocks.flatten :=
  ⟨flatten_of_placed glue empty, placed_of_flatten split⟩

/-- Starting at a cursor, visit every listed block, then check the continuation
at the first address following those blocks. -/
def Along (Code : Nat → List α → Prop) (start : Nat) :
    List (List α) → (Nat → Prop) → Prop
  | [], doneAt => doneAt start
  | block :: rest, doneAt => Code start block ∧ Along Code (start + block.length) rest doneAt

theorem along_append (Code : Nat → List α → Prop) (start : Nat) (left right : List (List α))
    (doneAt : Nat → Prop) :
    Along Code start (left ++ right) doneAt ↔
      Along Code start left (fun cursor => Along Code cursor right doneAt) := by
  induction left generalizing start with
  | nil => rfl
  | cons block rest ih => exact and_congr_right (fun _ => ih _)

/-- Splitting a right-associated emission preserves the terminal block, even
when that block is supplied by the caller. -/
theorem along_of_emitted (split : Splits Code) (blocks : List (List α)) (tail : List α) (start : Nat) :
    Code start (blocks.foldr List.append tail) →
      Along Code start blocks (fun cursor => Code cursor tail) := by
  induction blocks generalizing start with
  | nil => exact id
  | cons block rest ih =>
    intro installed
    obtain ⟨first, later⟩ := split start block _ installed
    exact ⟨first, ih _ later⟩

theorem emitted_of_along (glue : Glues Code) (blocks : List (List α)) (tail : List α) (start : Nat) :
    Along Code start blocks (fun cursor => Code cursor tail) →
      Code start (blocks.foldr List.append tail) := by
  induction blocks generalizing start with
  | nil => exact id
  | cons block rest ih =>
    rintro ⟨first, later⟩
    exact glue start block _ first (ih _ later)

theorem emitted_iff_along (split : Splits Code) (glue : Glues Code) (blocks : List (List α))
    (tail : List α) (start : Nat) :
    Code start (blocks.foldr List.append tail) ↔ Along Code start blocks (fun cursor => Code cursor tail) :=
  ⟨along_of_emitted split blocks tail start, emitted_of_along glue blocks tail start⟩

end Laws

/-! ## The byte model: a memory read as a partial function -/

section Bytes

variable {α : Type}

/-- The bytes are present in `memory` from `start` on. -/
def Bytes (memory : Nat → Option α) (start : Nat) (bytes : List α) : Prop :=
  ∀ (i : Nat) (inside : i < bytes.length), memory (start + i) = some bytes[i]

theorem Bytes.splits (memory : Nat → Option α) : Splits (Bytes memory) := by
  intro start first later present
  refine ⟨fun i inside => ?_, fun i inside => ?_⟩
  · have here := present i (by simp; omega)
    rwa [List.getElem_append_left inside] at here
  · have here := present (first.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at here
    simpa [Nat.add_assoc] using here

theorem Bytes.glues (memory : Nat → Option α) : Glues (Bytes memory) := by
  intro start first later present rest i inside
  by_cases before : i < first.length
  · rw [List.getElem_append_left before]
    exact present i before
  · have shifted := rest (i - first.length) (by simp at inside; omega)
    rw [List.getElem_append_right (by omega)]
    have same : start + first.length + (i - first.length) = start + i := by omega
    rwa [same] at shifted

theorem Bytes.empty (memory : Nat → Option α) (start : Nat) : Bytes memory start [] := by
  intro i inside
  simp at inside

theorem Bytes.placed_iff (memory : Nat → Option α) {blocks : List (List α)} {start : Nat} :
    Placed (Bytes memory) start blocks ↔ Bytes memory start blocks.flatten :=
  placed_iff_flatten (Bytes.splits memory) (Bytes.glues memory) (Bytes.empty memory)

end Bytes

/-! ## Controls -/

section Controls

/-- **Positive control.** Seven blocks with the lengths of one emitted store sequence (3, 3, 4, 3, 4, 21, 3): the
offsets come from the lengths alone, so every block's placement is one application of `block_of_flatten`. -/
theorem seven_blocks {memory : Nat → Option Nat} {start : Nat}
    {increment copy stride base locate stores root : List Nat}
    (l0 : increment.length = 3) (l1 : copy.length = 3) (l2 : stride.length = 4) (l3 : base.length = 3)
    (l4 : locate.length = 4) (l5 : stores.length = 21)
    (installed : Bytes memory start
      (increment ++ (copy ++ (stride ++ (base ++ (locate ++ (stores ++ root))))))) :
    Bytes memory (start + 3) copy ∧ Bytes memory (start + 17) stores ∧ Bytes memory (start + 38) root := by
  have flat : Bytes memory start [increment, copy, stride, base, locate, stores, root].flatten := by
    simpa using installed
  have placed := block_of_flatten (Bytes.splits memory) flat
  refine ⟨?_, ?_, ?_⟩
  · simpa [l0] using placed 1 (by simp)
  · simpa [l0, l1, l2, l3, l4] using placed 5 (by simp)
  · have last := placed 6 (by simp)
    simp only [offset_succ, offset_zero, l0, l1, l2, l3, l4, l5] at last
    simpa using last

/-- **Negative control.** A predicate that constrains only the total length does not split: the two-byte sequence
`[1, 2]` satisfies it while its first block `[1]` does not. -/
theorem length_only_not_splits : ¬ Splits (fun (_ : Nat) (bytes : List Nat) => bytes.length = 2) := by
  intro split
  have parts := split 0 [1] [2] rfl
  simp at parts

/-- The layout conclusion fails for that predicate, so the splitting law is needed, not decoration. -/
theorem length_only_not_placed :
    ¬ ((fun (_ : Nat) (bytes : List Nat) => bytes.length = 2) (0 + offset [[1], [2]] 0) ([[1], [2]] : List (List Nat))[0]) := by
  simp

end Controls

end Mettapedia.Machines.TIsa.CodeBlocks
