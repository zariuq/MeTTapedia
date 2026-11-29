import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceOpenMemory
import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutP1

/-! Opening a prepared segment by four ordinary t-ISA word stores. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.P1

open P1Source (Stmt Instr Region)
open P1WordExecution (QwordAccess)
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
  arenaAccess : QwordAccess (before.regions arenaRegion) (before.registers 3)
    (BitVec.ofNat 32 (WordRegion.offset site.payload)) (address layout.arena site.payload)
  handleAccess : QwordAccess (before.regions handleRegion) (before.registers 2)
    (BitVec.ofNat 32 (WordRegion.offset site.handle)) (address layout.handles site.handle)
  endAccess : QwordAccess (before.regions headerRegion) (before.registers 6) 8 (address layout.header 1)
  depthAccess : QwordAccess (before.regions headerRegion) (before.registers 6) 0 (address layout.header 0)
  payload : before.registers 10 = code
  handle : before.registers 9 = word seg.records.length
  nextEnd : before.registers 8 = word (seg.records.length + 1)
  nextDepth : before.registers 7 = word (seg.active.length + 1)

def installed (site : OpenSite layout seg) (code : Word) (before : WordState) : WordState :=
  (((before.store (address layout.arena site.payload) code).store
    (address layout.handles site.handle) (word seg.records.length)).store
    (address layout.header 1) (word (seg.records.length + 1))).store
    (address layout.header 0) (word (seg.active.length + 1))

private theorem open_store {before : WordState} {region : Region} {base source : P1Source.Reg}
    {disp : BitVec 32} {target : Nat} {value : Word}
    (live : (before.regions region).mode = .readWrite)
    (access : QwordAccess (before.regions region) (before.registers base) disp target)
    (register : before.registers source = value) :
    P1WordExecution.execute before (.instruction (.store .word64 region base disp source)) =
      .continuing (before.store target value) := by
  rw [← register]
  simp only [P1WordExecution.execute, P1WordExecution.store_qword before region base source disp target live access]

private theorem then_executes {before after : WordState} {head : Stmt} (tail : Stmt)
    (step : P1WordExecution.execute before head = .continuing after) :
    P1WordExecution.execute before (.seq head tail) = P1WordExecution.execute after tail := by
  simp only [P1WordExecution.execute, step, P1WordExecution.Flow.thenContinue]

theorem open_executes {site : OpenSite layout seg} {code : Word} {before : WordState}
    (ready : OpenReady site code before) :
    P1WordExecution.execute before (openProgram site) = .continuing (installed site code before) := by
  let a := before.store (address layout.arena site.payload) code
  let b := a.store (address layout.handles site.handle) (word seg.records.length)
  let c := b.store (address layout.header 1) (word (seg.records.length + 1))
  have one : P1WordExecution.execute before (.instruction (.store .word64 arenaRegion 3
      (BitVec.ofNat 32 (WordRegion.offset site.payload)) 10)) = .continuing a :=
    open_store ready.arenaWritable ready.arenaAccess ready.payload
  have two : P1WordExecution.execute a (.instruction (.store .word64 handleRegion 2
      (BitVec.ofNat 32 (WordRegion.offset site.handle)) 9)) = .continuing b :=
    open_store ready.handlesWritable ready.handleAccess ready.handle
  have three : P1WordExecution.execute b (.instruction (.store .word64 headerRegion 6 8 8)) = .continuing c :=
    open_store ready.headerWritable ready.endAccess ready.nextEnd
  have four : P1WordExecution.execute c (.instruction (.store .word64 headerRegion 6 0 7)) =
      .continuing (installed site code before) :=
    open_store ready.headerWritable ready.depthAccess ready.nextDepth
  rw [openProgram, then_executes _ one, then_executes _ two, then_executes _ three]
  exact four

theorem open_exact {codec : Codes Frame} (site : OpenSite layout seg) (valid : seg.Valid)
    (frame : Frame) (code : Word) (before : WordState)
    (memory : Represents (read before) layout codec seg) (encoded : codec.encode frame = some code)
    (ready : OpenReady site code before) :
    P1WordExecution.execute before (openProgram site) = .continuing (installed site code before) ∧
      Represents (read (installed site code before)) layout codec (push seg frame) ∧
      (push seg frame).Valid ∧ ChoiceSegment.view (push seg frame) = frame :: ChoiceSegment.view seg := by
  refine ⟨open_executes ready, memory.after_open site frame code encoded ?_ ?_ ?_ ?_ ?_ ?_,
    ChoiceSegment.push_valid valid frame, ChoiceSegment.push_view valid frame⟩
  · simp only [read, installed, P1WordExecution.State.store, Function.update_self]
  · simp only [read, installed, P1WordExecution.State.store, Function.update_self,
      Function.update_of_ne (distinct_words layout.header (by decide : (1 : Fin 2) ≠ 0))]
  · simp only [read, installed, P1WordExecution.State.store, Function.update_self,
      Function.update_of_ne (layout.separateHandles.words 0 _).symm,
      Function.update_of_ne (layout.separateHandles.words 1 _).symm]
  · simp only [read, installed, P1WordExecution.State.store, Function.update_self,
      Function.update_of_ne (layout.separateArena.words 0 _).symm,
      Function.update_of_ne (layout.separateArena.words 1 _).symm,
      Function.update_of_ne (site.separated.words _ _).symm]
  · intro i value earlier old
    simpa only [read, installed, P1WordExecution.State.store,
      Function.update_of_ne (layout.separateHandles.words 0 i).symm,
      Function.update_of_ne (layout.separateHandles.words 1 i).symm,
      Function.update_of_ne (distinct_words layout.handles earlier),
      Function.update_of_ne (site.separated.words i _)] using old
  · intro i value earlier old
    simpa only [read, installed, P1WordExecution.State.store,
      Function.update_of_ne (layout.separateArena.words 0 i).symm,
      Function.update_of_ne (layout.separateArena.words 1 i).symm,
      Function.update_of_ne (distinct_words layout.arena earlier),
      Function.update_of_ne (site.separated.words _ i).symm] using old

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory.P1
