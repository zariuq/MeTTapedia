module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterInstruction
public import Mettapedia.Machines.TIsa.StoreInstructions.WordDecisionProgram
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLoads

/-!
# Register-code dispatch over resident operand words

The descriptor contains an operand, not a preselected exit. In
particular the native block compares the candidate count before
considering any singleton reply. It also checks the current match.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatch

open RegisterInstruction (Fields Tag)
open NativeDecisions (Tree)
open PackedOccurrences (Codes)

def tree : Tree :=
  .test .equal 9 2
    (.test .equal 7 1 (.leaf (.returned : Tag).word)
      (.test .equal 8 0 (.leaf (.failed : Tag).word)
        (.test .lessUnsigned 1 8 (.leaf (.choice : Tag).word)
          (.test .equal 10 0 (.leaf (.failed : Tag).word) (.leaf (.advance : Tag).word)))))
    (.leaf (.wrongMatch : Tag).word)

def registers (fields : Fields) (current : Word) (r : Fin 16) : Word :=
  match r.val with
  | 0 => 0 | 1 => 1 | 2 => fields.expected
  | 7 => fields.terminal | 8 => fields.count | 9 => current | 10 => fields.update
  | _ => 0

theorem reads (r : Fin 16) (member : r ∈ tree.reads) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
  revert r
  decide +kernel

theorem readable : WordDecisionProgram.Readable tree := by
  unfold WordDecisionProgram.Readable
  decide +kernel

theorem chooses (fields : Fields) (current : Word) :
    tree.answer (registers fields current) = (fields.route current).word := by
  have eqWord (a b : Word) : ((a == b) = true) ↔ a = b := beq_iff_eq
  simp only [tree, Tree.answer, registers, Comparison.evaluate, eqWord, Fields.route]
  by_cases same : current = fields.expected
  · simp [same]
    split_ifs <;> rfl
  · simp [same]

def readTag (word : Word) : Option Tag :=
  if word = 0 then some .failed
  else if word = 1 then some .returned
  else if word = 2 then some .choice
  else if word = 3 then some .advance
  else if word = 4 then some .wrongMatch
  else none

theorem read_tag (tag : Tag) : readTag (tag.word.zeroExtend 64) = some tag := by
  cases tag <;> rfl

section Semantics

open Derivation (Matcher Store)
open Derivation.Conditions (PointedMatch Answers RegisterCode)
open RegisterInstruction (Operands Transfer prepare transfer complete decodeUpdate)

variable {F T V B : Type}

def readStep (codec : Codes (PointedMatch V B)) (operands : Operands F T V B) (code : RegisterCode F T)
    (fields : Fields) (current tag : Word) : Option (Transfer F T V B) :=
  (codec.decode current).bind fun seed =>
    (decodeUpdate codec fields.update).bind fun update =>
      (readTag tag).bind (transfer {operands with update} code seed)

theorem entry_exact [DecidableEq V] (codec : Codes (PointedMatch V B)) (M : Matcher T V B)
    (A : Answers F T V B) (s : Store V) (code : RegisterCode F T) (seed : PointedMatch V B)
    {fields : Fields} (packed : RegisterInstruction.pack codec (prepare M A s code seed) seed = some fields) :
    (readStep codec (prepare M A s code seed) code fields fields.expected
      ((tree.answer (registers fields fields.expected)).zeroExtend 64)).map (complete M A s) =
      some (RegisterCode.execute M A s code seed) := by
  obtain ⟨exactSeed, update, dispatch⟩ := RegisterInstruction.route_exact _ _ _ packed
  rw [chooses, readStep, exactSeed, Option.bind_some, update, Option.bind_some, read_tag, Option.bind_some, dispatch]
  exact RegisterInstruction.local_exact M A s code seed

end Semantics

/-! ## Resident four-word operands -/

abbrev Bank := WordRegion.Region 4

def words (fields : Fields) : WordFrameTransfer.Words 4 := fun i =>
  match i.val with | 0 => fields.terminal | 1 => fields.count | 2 => fields.update | _ => fields.expected

namespace X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads)
open X86PlacedScalar (Code)
open NativeLoads (Load)

local instance : MemoryPrimitives := X86Memory.ordinary

def pointerReg : NativeLoads.Base := ⟨3, by decide, by decide⟩

def load (bank : Bank) (fields : Fields) (slot : Fin 4) (dst : Fin 16) (apart : dst ≠ 3) :
    Load pointerReg bank.pointer :=
  ⟨dst, apart.symm, BitVec.ofNat 32 (WordRegion.offset slot), bank.cell slot, words fields slot⟩

def loads (bank : Bank) (fields : Fields) : List (Load pointerReg bank.pointer) :=
  [load bank fields 0 7 (by decide), load bank fields 1 8 (by decide),
    load bank fields 2 10 (by decide), load bank fields 3 2 (by decide)]

def emit (bank : Bank) (fields : Fields) (start exit : Nat) : List Nat :=
  NativeLoads.emitted (loads bank fields) ++ NativeDecisions.emit 11 exit tree (start + 28)

theorem size (bank : Bank) (fields : Fields) (start exit : Nat) :
    (emit bank fields start exit).length = 28 + tree.width := by
  simp only [emit, List.length_append, NativeLoads.emitted_size, NativeDecisions.size,
    show (loads bank fields).length = 4 from rfl]

structure Placed (image : NativeImage.View) (bank : Bank) (fields : Fields) (start exit : Nat) : Prop where
  operands : Code image start (NativeLoads.emitted (loads bank fields))
  decision : NativeDecisions.Placed image 11 exit (start + 28) tree

theorem placed_of_emitted (image : NativeImage.View) (bank : Bank) (fields : Fields) (start exit : Nat)
    (room : start + (emit bank fields start exit).length ≤ image.size)
    (target : exit ≤ image.size) (short : image.size < 2^31)
    (installed : Code image start (emit bank fields start exit)) : Placed image bank fields start exit := by
  obtain ⟨lead, next⟩ := NativeWords.code_append
    (show Code image start (NativeLoads.emitted (loads bank fields) ++ _) from installed)
  rw [NativeLoads.emitted_size, show (loads bank fields).length = 4 from rfl] at next
  simp only [emit, List.length_append, NativeLoads.emitted_size, NativeDecisions.size, loads, List.length_cons,
    List.length_nil] at room
  exact ⟨lead, NativeDecisions.placed_of_emitted image 11 exit tree (start + 28) (by omega) target short next⟩

def clobbers (bank : Bank) (fields : Fields) : Finset Register :=
  NativeLoads.clobbers (loads bank fields) ∪ NativeDecisions.clobbers 11

theorem fetched (bank : Bank) (fields : Fields) (current : Word)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start exit : Nat} {before : X86RegisterRefinement.State}
    (point : At image before base start) (controls : Controls before)
    (room : start + 28 ≤ image.size) (placed : Placed image bank fields start exit)
    (pointer : lookup before 3 = some bank.pointer)
    (resident : WordFrameTransfer.X86.Ready bank (words fields) before)
    (zero : lookup before 0 = some 0) (one : lookup before 1 = some 1) (matchReg : lookup before 9 = some current) :
    letI : OtherOpcodeHandlers := NativeLoads.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (4 + tree.cost (registers fields current))).run before = .ok () after ∧
      X86StateFrame.Frame (clobbers bank fields) ∅ before after ∧
      lookup after 11 = some ((fields.route current).word.zeroExtend 64) ∧
      lookup after 10 = some fields.update ∧ lookup after 9 = some current ∧
      Nonempty (At image after base exit) := by
  let : OtherOpcodeHandlers := NativeLoads.handlers other extra
  let : VectorOpcodeHandlers := vector
  have different : (loads bank fields).Pairwise (fun x y => x.destination ≠ y.destination) := by
    simp [loads, load, List.pairwise_cons]
  obtain ⟨middle, lead, frame, values, ⟨next⟩⟩ :=
    NativeLoads.fetched other extra vector point controls (loads bank fields) room placed.operands pointer
      (by intro item here
          simp only [loads, List.mem_cons, List.not_mem_nil, or_false] at here
          rcases here with rfl | rfl | rfl | rfl
          exacts [resident 0, resident 1, resident 2, resident 3])
      different
  have preserved (r : Fin 16) (which : r = 0 ∨ r = 1 ∨ r = 9) :
      key r ∉ NativeLoads.clobbers (loads bank fields) := by
    rcases which with rfl | rfl | rfl <;>
      simp [loads, load, NativeLoads.clobbers, NativeWords.touched, NativeLoads.Load.wiring]
    all_goals decide
  have arguments : ∀ r ∈ tree.reads, lookup middle r = some (registers fields current r) := by
    intro r member
    rcases reads r member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (frame.lookup 0 (preserved 0 (Or.inl rfl))).trans zero
    · exact (frame.lookup 1 (preserved 1 (Or.inr (Or.inl rfl)))).trans one
    · exact values (load bank fields 3 2 (by decide)) (by simp [loads])
    · exact values (load bank fields 0 7 (by decide)) (by simp [loads])
    · exact values (load bank fields 1 8 (by decide)) (by simp [loads])
    · exact (frame.lookup 9 (preserved 9 (Or.inr (Or.inr rfl)))).trans matchReg
    · exact values (load bank fields 2 10 (by decide)) (by simp [loads])
  obtain ⟨after, decision, finish, tag, endpoint⟩ :=
    NativeDecisions.fetched (X86PlacedFrameAddress.nativeBase other) extra vector 11 tree
      (registers fields current) next placed.decision arguments
  rw [chooses] at tag
  exact ⟨after, X86FuelPrefix.fetches_then 4 _ before middle after lead decision,
    by simpa only [clobbers, Finset.empty_union] using frame.trans finish, tag,
    (finish.lookup 10 (by decide)).trans (arguments 10 (by decide)),
    (finish.lookup 9 (by decide)).trans (arguments 9 (by decide)), endpoint⟩

end X86

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatch
