module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenMemory
public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutTIsa

/-! Opening a prepared segment by four ordinary t-ISA word stores. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.TIsa

open SourceSyntax (Stmt Instr Region)
open WordExecution (Access)
open ChoiceSegment (Segment push)
open WordFrameTransfer (address)
open PackedOccurrences (Codes)

variable {Frame : Type} {stackSlots recordSlots : Nat}
variable {layout : Layout stackSlots recordSlots} {seg : Segment Frame}

def handleRegion : Region := 4
def arenaRegion : Region := 3

def openProgram (site : OpenSite layout seg) : Stmt :=
  .seq (.instruction (.store .word64 arenaRegion 3
      (BitVec.ofNat 32 (WordRegion.offset site.payload)) 10))
    (.seq (.instruction (.store .word64 handleRegion 2
      (BitVec.ofNat 32 (WordRegion.offset site.handle)) 9))
      (.seq (.instruction (.store .word64 headerRegion 6 8 8))
        (.instruction (.store .word64 headerRegion 6 0 7))))

structure OpenReady (site : OpenSite layout seg) (code : Word) (before : WordState) : Prop where
  arenaWritable : (before.regions arenaRegion).mode = .readWrite
  handlesWritable : (before.regions handleRegion).mode = .readWrite
  headerWritable : (before.regions headerRegion).mode = .readWrite
  arenaAccess : Access (before.regions arenaRegion) (before.registers 3)
    (BitVec.ofNat 32 (WordRegion.offset site.payload)) 8 (address layout.arena site.payload)
  handleAccess : Access (before.regions handleRegion) (before.registers 2)
    (BitVec.ofNat 32 (WordRegion.offset site.handle)) 8 (address layout.handles site.handle)
  endAccess : Access (before.regions headerRegion) (before.registers 6) 8 8 (address layout.header 1)
  depthAccess : Access (before.regions headerRegion) (before.registers 6) 0 8 (address layout.header 0)
  payload : before.registers 10 = code
  handle : before.registers 9 = word seg.records.length
  nextEnd : before.registers 8 = word (seg.records.length + 1)
  nextDepth : before.registers 7 = word (seg.active.length + 1)

def installed (site : OpenSite layout seg) (code : Word) (before : WordState) : WordState :=
  (((before.store (address layout.arena site.payload) code).store
    (address layout.handles site.handle) (word seg.records.length)).store
    (address layout.header 1) (word (seg.records.length + 1))).store
    (address layout.header 0) (word (seg.active.length + 1))

private theorem open_store {before : WordState} {region : Region} {base source : SourceSyntax.Reg}
    {disp : BitVec 32} {target : Nat} {value : Word}
    (live : (before.regions region).mode = .readWrite)
    (access : Access (before.regions region) (before.registers base) disp 8 target)
    (register : before.registers source = value) :
    WordExecution.execute before (.instruction (.store .word64 region base disp source)) =
      .continuing (before.store target value) := by
  rw [← register]
  simp only [WordExecution.execute, WordExecution.store_qword before region base source disp target live access]

private theorem then_executes {before after : WordState} {head : Stmt} (tail : Stmt)
    (step : WordExecution.execute before head = .continuing after) :
    WordExecution.execute before (.seq head tail) = WordExecution.execute after tail := by
  simp only [WordExecution.execute, step, Structured.Flow.thenContinue]

theorem open_executes {site : OpenSite layout seg} {code : Word} {before : WordState}
    (ready : OpenReady site code before) :
    WordExecution.execute before (openProgram site) = .continuing (installed site code before) := by
  let a := before.store (address layout.arena site.payload) code
  let b := a.store (address layout.handles site.handle) (word seg.records.length)
  let c := b.store (address layout.header 1) (word (seg.records.length + 1))
  have one : WordExecution.execute before (.instruction (.store .word64 arenaRegion 3
      (BitVec.ofNat 32 (WordRegion.offset site.payload)) 10)) = .continuing a :=
    open_store ready.arenaWritable ready.arenaAccess ready.payload
  have two : WordExecution.execute a (.instruction (.store .word64 handleRegion 2
      (BitVec.ofNat 32 (WordRegion.offset site.handle)) 9)) = .continuing b :=
    open_store ready.handlesWritable ready.handleAccess ready.handle
  have three : WordExecution.execute b (.instruction (.store .word64 headerRegion 6 8 8)) = .continuing c :=
    open_store ready.headerWritable ready.endAccess ready.nextEnd
  have four : WordExecution.execute c (.instruction (.store .word64 headerRegion 6 0 7)) =
      .continuing (installed site code before) :=
    open_store ready.headerWritable ready.depthAccess ready.nextDepth
  rw [openProgram, then_executes _ one, then_executes _ two, then_executes _ three]
  exact four

theorem open_exact {codec : Codes Frame} (site : OpenSite layout seg) (valid : seg.Valid)
    (frame : Frame) (code : Word) (before : WordState)
    (memory : Represents (read before) layout codec seg) (encoded : codec.encode frame = some code)
    (ready : OpenReady site code before) :
    WordExecution.execute before (openProgram site) = .continuing (installed site code before) ∧
      Represents (read (installed site code before)) layout codec (push seg frame) ∧
      (push seg frame).Valid ∧ ChoiceSegment.view (push seg frame) = frame :: ChoiceSegment.view seg := by
  refine ⟨open_executes ready, memory.after_open site frame code encoded ?_ ?_ ?_ ?_ ?_ ?_,
    ChoiceSegment.push_valid valid frame, ChoiceSegment.push_view valid frame⟩
  · simp only [read, installed]
    exact WordExecution.State.word_store_same _ _ _
  · simp only [read, installed]
    rw [WordExecution.State.word_store_apart _ _ _ _
      (apart_words layout.header (by decide : (1 : Fin 2) ≠ 0)), WordExecution.State.word_store_same]
  · simp only [read, installed]
    rw [WordExecution.State.word_store_apart _ _ _ _ (layout.separateHandles.apart 0 _),
      WordExecution.State.word_store_apart _ _ _ _ (layout.separateHandles.apart 1 _),
      WordExecution.State.word_store_same]
  · simp only [read, installed]
    rw [WordExecution.State.word_store_apart _ _ _ _ (layout.separateArena.apart 0 _),
      WordExecution.State.word_store_apart _ _ _ _ (layout.separateArena.apart 1 _),
      WordExecution.State.word_store_apart _ _ _ _ (site.separated.apart _ _),
      WordExecution.State.word_store_same]
  · intro i value earlier old
    simp only [read, installed]
    rw [WordExecution.State.word_store_apart _ _ _ _ (layout.separateHandles.apart 0 i),
      WordExecution.State.word_store_apart _ _ _ _ (layout.separateHandles.apart 1 i),
      WordExecution.State.word_store_apart _ _ _ _ (apart_words layout.handles earlier),
      WordExecution.State.word_store_apart _ _ _ _ (site.separated.apart i _).symm]
    exact old
  · intro i value earlier old
    simp only [read, installed]
    rw [WordExecution.State.word_store_apart _ _ _ _ (layout.separateArena.apart 0 i),
      WordExecution.State.word_store_apart _ _ _ _ (layout.separateArena.apart 1 i),
      WordExecution.State.word_store_apart _ _ _ _ (site.separated.apart _ i),
      WordExecution.State.word_store_apart _ _ _ _ (apart_words layout.arena earlier)]
    exact old

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.TIsa
