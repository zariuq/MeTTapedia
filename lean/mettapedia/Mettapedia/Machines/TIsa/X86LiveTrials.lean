module

public import Mettapedia.Machines.TIsa.X86LiveQuestion
public import Mettapedia.Machines.TIsa.X86BoundedLoadControls

/-!
# Reading a comparison by its exit address

At 4096 the caller and book words are in RDI and RSI. After the
comparison the six-byte branch either jumps over one byte or falls
through. The second layout deliberately puts both exits at 4105.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.LiveQuestionComparison.Trials

open _root_.X86Registers X86RegisterRefinement X86Execution X86PreparedCompare
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings LiveCalls
local instance : MemoryPrimitives := X86Memory.ordinary

def offset (separate : Bool) : BitVec 32 := if separate then 1 else 0

def cells (condition : Comparison) (separate : Bool) : List (Nat × BitVec 8) :=
  [(4096,0x48),(4097,0x39),(4098,0xf7),(4099,0x0f),
   (4100,X86NativeJcc.opcode (negative condition)),
   (4101,if separate then 1 else 0),(4102,0),(4103,0),(4104,0)]

def before (condition : Comparison) (separate : Bool) (x y : Word) : State :=
  let seed := X86BoundedLoad.Controls.before
  { seed with
    regs := (seed.regs.insert .rdi x).insert .rsi y
    mem := Std.ExtHashMap.ofList (cells condition separate) }

variable (c : Comparison) (separate : Bool) (x y : Word)

theorem byte (pos : Nat) (v : BitVec 8) (present : (pos,v) ∈ cells c separate) :
    (before c separate x y).mem.get? pos = some v :=
  Std.ExtHashMap.getElem?_ofList_of_mem (by simp) (by cases c <;> cases separate <;> decide) present

def window : X86LegacyFetch.Window (before c separate x y) (0x39#8) true 6 7 where
  address := 4096#48
  opcodeAddress := 4097#48
  modrmAddress := 4098#48
  next := 4099#48
  control := X86BoundedLoad.Controls.modeControl
  attributes := X86BoundedLoad.Controls.attributes
  step1 := by decide
  step2 := by decide
  step3 := by decide
  status := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  fault := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  msrs := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  segments := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  longMode := by decide
  codeMode := by decide
  application := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  rip := by simp [before,X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  prefixByte := byte c separate x y 4096 0x48 (by simp [cells])
  opcodeByte := byte c separate x y 4097 0x39 (by simp [cells])
  modrmByte := byte c separate x y 4098 0xf7 (by simp [cells])

theorem memory :
    codeLoaded (before c separate x y) (4099#48).toInt
      (X86NativeJcc.code (negative c) (offset separate)) := by
  intro i v hv
  have within := (List.getElem?_eq_some_iff.mp hv).1
  rw [X86NativeJcc.code_length] at within
  apply byte
  have actual := congrArg (fun r : Option Nat => r.getD 0) hv
  change ((X86NativeJcc.code (negative c) (offset separate))[i]?).getD 0 = v at actual
  rw [← actual]
  clear actual hv
  interval_cases i <;> cases separate <;> cases c <;> decide

def branch : BranchSite (before c separate x y) c (window c separate x y).next where
  target := if separate then 4106 else 4105
  displacement := offset separate
  upper := by change (4099#48).toInt + 6 < (2 ^ 47 : Int); decide
  jump := by
    change (if separate then (4106#48) else 4105).toInt = (4099#48).toInt + 6 + (offset separate).toInt
    cases separate <;> decide
  bytes := memory c separate x y

theorem words :
    lookup (before c separate x y) 7 = some x ∧ lookup (before c separate x y) 6 = some y ∧
    (before c separate x y).regs.get? .rflags = some (512#32) ∧
    (before c separate x y).regs.get? .log_register_writes = some false := by
  simp [before,lookup,key, X86BoundedLoad.Controls.before,Std.ExtDHashMap.get?_insert]
  exact ⟨rfl,rfl⟩

theorem exits (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run (before c separate x y) = .ok () after ∧
      RegisterFrame {.rflags, .rip} (before c separate x y) after ∧
      (after.regs.get? .rip = some (4105#64) ↔
        c.evaluate x y = true ∨ separate = false) := by
  obtain ⟨hl,hr,hf,hq⟩ := words c separate x y
  have eq : (branch c separate x y).displacement.toInt = 0 ↔ separate = false := by
    change (offset separate).toInt = 0 ↔ separate = false
    cases separate <;> decide
  obtain ⟨after, run, frame, answer⟩ := read_branch other extra vector _ _ _
    (window c separate x y) _ _ _ _ hl hr hf hq (branch c separate x y)
  rw [eq] at answer
  exact ⟨after, run, frame, answer⟩


/-- A suspended computation requests a specific row. The book returns
the successor at that row, which the continuation doubles. -/
def shelves : Book Word Word Word := fun n => (n,n+1)
def waiting : View Word Word Word := fun q => some (.inl (q, fun n => n+n))
abbrev Token := Word ⊕ Row Bool Word Word Word Word

def desk (q : Word) : Access.Readout Token Bool Bool :=
  let slots : Bool → Token := fun pos =>
    if pos then .inr (.library shelves) else .inr (.task true q)
  ⟨fun pos => some (slots pos), fun r => Finset.univ.filter (fun pos => r (slots pos)), []⟩

theorem invocation (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run (before .equal true x y) = .ok () after ∧
      RegisterFrame {.rflags, .rip} (before .equal true x y) after ∧
      LiveCalls.run waiting (desk x) (false,false,some y) =
        if after.regs.get? .rip = some (4105#64) then
          (some (true,(y+1)+(y+1)),8) else (none,7) := by
  obtain ⟨after, fetched, frame, answer⟩ := exits .equal true x y other extra vector
  refine ⟨after,fetched,frame,?_⟩
  rw [asked waiting (desk x) (i := false) (j := true) (x := x) (q := x) (k := fun n => n+n)
    (b := shelves) false y rfl rfl rfl]
  by_cases matchRow : x = y <;> simp [answer,Comparison.evaluate,shelves,matchRow]

theorem selected_eight :
    LiveCalls.run waiting (desk 8) (false,false,some 8) = (some (true,18),8) ∧
    LiveCalls.run waiting (desk 8) (false,false,some 7) = (none,7) ∧
    LiveCalls.run waiting (desk 8) (false,false,some 9) = (none,7) ∧
    Comparison.lessUnsigned.evaluate (7#64) 7 = false ∧
    Comparison.lessUnsigned.evaluate (7#64) 8 = true ∧
    Comparison.lessUnsigned.evaluate (7#64) 9 = true := by
  decide +kernel

/-- The order on words does not specify whether a guard uses natural or
two's-complement arithmetic. The same operands exhibit the difference. -/
theorem signed_guard :
    Comparison.lessUnsigned.evaluate (7#64) (0xffffffffffffffff#64) = true ∧
    Comparison.lessSigned.evaluate (7#64) (0xffffffffffffffff#64) = false := by
  decide +kernel

end Mettapedia.Machines.TIsa.LiveQuestionComparison.Trials
