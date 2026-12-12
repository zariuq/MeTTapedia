module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals
public import Mettapedia.Machines.TIsa.StoreInstructions.WordRegion
public import Mettapedia.Machines.TIsa.StoreInstructions.MemoryBinding

/-!
# Initialize a finite selection of distinct native words

Only the selected words are written. In particular,
restoring a length field has no effect on records that
will become inactive when the length changes.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeLiteralBlock

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code)
open NativeWords (Move written)
open MemoryBinding (Native bitWire)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {n : ℕ}

def move (bank : WordRegion.Region n) (change : Fin n × Word) : Move bank.pointer bank.pointer :=
  ⟨.literal change.2, change.2, BitVec.ofNat 32 (WordRegion.offset change.1), bank.cell change.1⟩

def moves (bank : WordRegion.Region n) (changes : List (Fin n × Word)) :=
  changes.map (move bank)

def setBase (ptr : Word) : List NativeRegisterLiterals.Literal := [⟨6, ptr⟩]

def emit (bank : WordRegion.Region n) (changes : List (Fin n × Word)) : List ℕ :=
  NativeRegisterLiterals.emit (setBase bank.pointer) ++ NativeWords.emitted bitWire (moves bank changes)

def bytes (bank : WordRegion.Region n) (changes : List (Fin n × Word)) : Finset ℕ :=
  written (moves bank changes)

theorem extent (bank : WordRegion.Region n) (changes : List (Fin n × Word)) :
    (emit bank changes).length = 10 + NativeWords.size bitWire (moves bank changes) := by
  rw [emit, List.length_append, NativeWords.emitted_size]
  rfl

theorem apart (bank : WordRegion.Region n) (changes : List (Fin n × Word)) {hold : Finset ℕ}
    (different : ∀ i v, (i, v) ∈ changes → Disjoint hold (footprint (bank.cell i).address)) :
    Disjoint hold (bytes bank changes) := by
  apply NativeWords.apart_written
  intro change member
  obtain ⟨⟨i, v⟩, found, rfl⟩ := List.mem_map.mp member
  exact different i v found

theorem member_bytes (bank : WordRegion.Region n) {changes : List (Fin n × Word)} {i : Fin n} {v : Word}
    (member : (i, v) ∈ changes) : footprint (bank.cell i).address ⊆ bytes bank changes := by
  have listed : move bank (i, v) ∈ moves bank changes := List.mem_map_of_mem member
  change footprint (move bank (i, v)).cell.address ⊆ written (moves bank changes)
  exact NativeWords.member_written (m := move bank (i, v)) (moves := moves bank changes) listed

theorem written_at (bank : WordRegion.Region n) {changes : List (Fin n × Word)} {byte : ℕ}
    (member : byte ∈ bytes bank changes) :
    ∃ i v, (i, v) ∈ changes ∧ byte ∈ footprint (bank.cell i).address := by
  induction changes with
  | nil => exact (Finset.notMem_empty byte member).elim
  | cons first rest ih =>
    change byte ∈ footprint (bank.cell first.1).address ∪ bytes bank rest at member
    rcases Finset.mem_union.mp member with here | later
    · exact ⟨first.1, first.2, List.mem_cons_self, here⟩
    · obtain ⟨i, v, found, wrote⟩ := ih later
      exact ⟨i, v, List.mem_cons_of_mem _ found, wrote⟩

theorem separate (bank : WordRegion.Region n) {changes : List (Fin n × Word)}
    (distinct : (changes.map Prod.fst).Nodup) : NativeWords.Separate (moves bank changes) := by
  unfold NativeWords.Separate moves
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at distinct
  exact distinct.imp fun different => bank.separate_words different

abbrev clobbers : Finset Register := {.rsi, .rax, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (bank : WordRegion.Region n) (changes : List (Fin n × Word))
    (point : At image before base start) (controls : Controls before)
    (room : start + (emit bank changes).length ≤ image.size) (code : Code image start (emit bank changes))
    (distinct : (changes.map Prod.fst).Nodup) (safe : CodeApart image base (bytes bank changes)) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (1 + 2 * changes.length)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (bytes bank changes) before after ∧
      (∀ i v, (i, v) ∈ changes → Reads after (bank.cell i).address v) ∧
      Nonempty (At image after base (start + (emit bank changes).length)) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨baseCode, put⟩ := NativeWords.code_append (show Code image start
    (NativeRegisterLiterals.emit (setBase bank.pointer) ++ NativeWords.emitted bitWire (moves bank changes)) from code)
  have width := extent bank changes
  rw [width] at room
  obtain ⟨active, opened, init, values, ⟨atBlock⟩⟩ :=
    NativeRegisterLiterals.fetched other extra vector point (setBase bank.pointer) (by change start + 10 ≤ _; omega)
      baseCode (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  have ready : ∀ m ∈ moves bank changes, m.source.Ready active m.value := by
    intro m found
    obtain ⟨field, _, rfl⟩ := List.mem_map.mp found
    rfl
  have noReads : ∀ m ∈ moves bank changes, Disjoint m.source.uses (bytes bank changes) := by
    intro m found
    obtain ⟨field, _, rfl⟩ := List.mem_map.mp found
    simp [move, NativeWords.Source.uses]
  have checked := NativeWords.checked_of_emitted bitWire image (start + 10) (moves bank changes)
    (by rw [NativeWords.emitted_size]; omega) put
  obtain ⟨after, ran, framed, stored, atEnd⟩ :=
    NativeWords.fetch_all (X86IndexedAddress.handlers other extra) vector bitWire (moves bank changes) atBlock
      (controls.transport init (NativeRegisterLiterals.clobbers_data _)) checked (values 6 _ rfl) (values 6 _ rfl)
      ready noReads (separate bank distinct) safe
  have linked : NativeWords.handlers (X86IndexedAddress.handlers other extra) = X86IndexedAddress.handlers other extra := rfl
  rw [linked] at ran
  have joined := X86FuelPrefix.fetches_then 1 (2 * (moves bank changes).length) before active after opened ran
  have result : X86StateFrame.Frame clobbers (bytes bank changes) before after := by
    apply (init.trans framed).mono
    · change (({Register.rsi, Register.rip} : Finset Register) ∪ ∅) ∪ {.rax, .rip} ⊆ clobbers
      decide
    · simp only [Finset.empty_union, bytes]
      exact Finset.Subset.refl _
  refine ⟨after, by simpa only [moves, List.length_map] using joined, result, ?_, ?_⟩
  · intro i v mem
    exact stored (move bank (i, v)) (List.mem_map.mpr ⟨(i, v), mem, rfl⟩)
  · rw [width, ← Nat.add_assoc]
    exact atEnd

/-- Consecutive blocks can use different base addresses and capacities. -/
structure Block where
  length : ℕ
  bank : WordRegion.Region length
  changes : List (Fin length × Word)
  distinct : (changes.map Prod.fst).Nodup

def Block.instructions (b : Block) : ℕ := 1 + 2 * b.changes.length
def Block.code (b : Block) := emit b.bank b.changes
def Block.writes (b : Block) := bytes b.bank b.changes
def Block.Ready (b : Block) (state : Native) : Prop :=
  ∀ i v, (i, v) ∈ b.changes → Reads state (b.bank.cell i).address v

theorem Block.Ready.kept {b : Block} {before after : Native} {regs : Finset Register} {touched : Finset ℕ}
    (known : b.Ready before) (frame : X86StateFrame.Frame regs touched before after) (other : Disjoint b.writes touched) :
    b.Ready after :=
  fun i v member => (known i v member).preserved frame (other.mono_left (member_bytes b.bank member))

def sequence : List Block → List ℕ
  | [] => []
  | first :: rest => first.code ++ sequence rest

def touched : List Block → Finset ℕ
  | [] => ∅
  | first :: rest => first.writes ∪ touched rest

def cost : List Block → ℕ
  | [] => 0
  | first :: rest => first.instructions + cost rest

theorem member_touched {b : Block} {bs : List Block} (listed : b ∈ bs) : b.writes ⊆ touched bs := by
  induction bs with
  | nil => exact (List.not_mem_nil listed).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp listed with rfl | tail
    · exact Finset.subset_union_left
    · exact (ih tail).trans Finset.subset_union_right

theorem apart_touched {bs : List Block} {known : Finset ℕ}
    (outside : ∀ b ∈ bs, Disjoint known b.writes) : Disjoint known (touched bs) := by
  induction bs with
  | nil => simp [touched]
  | cons first rest ih =>
    exact Finset.disjoint_union_right.mpr ⟨outside first List.mem_cons_self, ih (fun b h => outside b (List.mem_cons_of_mem _ h))⟩

theorem fetched_sequence (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (blocks : List Block) (point : At image before base start) (controls : Controls before)
    (room : start + (sequence blocks).length ≤ image.size) (code : Code image start (sequence blocks))
    (distinct : blocks.Pairwise (fun a b => Disjoint a.writes b.writes))
    (safe : CodeApart image base (touched blocks)) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (cost blocks)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (touched blocks) before after ∧
      (∀ b ∈ blocks, b.Ready after) ∧ Nonempty (At image after base (start + (sequence blocks).length)) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  induction blocks generalizing before start with
  | nil =>
    exact ⟨before, rfl, X86StateFrame.Frame.refl _ _ _, fun _ impossible => (List.not_mem_nil impossible).elim,
      ⟨Nat.add_zero start ▸ point⟩⟩
  | cons first rest ih =>
    obtain ⟨setupCode, remaining⟩ := NativeWords.code_append (show Code image start (first.code ++ sequence rest) from code)
    simp only [sequence, List.length_append, ← Nat.add_assoc] at room
    have steps := List.pairwise_cons.mp distinct
    obtain ⟨middle, opened, wrote, stored, ⟨onward⟩⟩ :=
      fetched other extra vector first.bank first.changes point controls (by exact (Nat.le_add_right _ _).trans room)
        setupCode first.distinct (safe.mono Finset.subset_union_left)
    obtain ⟨after, ran, changes, ready, endpoint⟩ :=
      ih onward (controls.transport wrote clobbers_data) room remaining steps.2 (safe.mono Finset.subset_union_right)
    refine ⟨after, X86FuelPrefix.fetches_then first.instructions (cost rest) before middle after opened ran,
      (wrote.trans changes).mono (by simp) (Finset.Subset.refl _), ?_, ?_⟩
    · intro b member
      rcases List.mem_cons.mp member with rfl | later
      · exact Block.Ready.kept stored changes (apart_touched steps.1)
      · exact ready _ later
    · simpa only [sequence, Block.code, List.length_append, Nat.add_assoc] using endpoint

end Mettapedia.Machines.TIsa.StoreInstructions.NativeLiteralBlock
