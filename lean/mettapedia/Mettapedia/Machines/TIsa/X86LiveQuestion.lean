module

public import Mettapedia.Machines.TIsa.LiveQuestionComparison
public import Mettapedia.Machines.TIsa.X86PreparedCompare

/-!
# The branch comparing a suspended request with a book entry

Two fetches suffice for the comparison after the operands are in registers.
The information in the final instruction pointer depends on the jump
displacement. A zero displacement hides both outcomes from this observer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.LiveQuestionComparison

open _root_.X86Registers X86RegisterRefinement X86Execution X86PreparedCompare
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings LiveCalls
local instance : MemoryPrimitives := X86Memory.ordinary

theorem same_address_iff {st : State} {c : Comparison} {start : BitVec 48}
    (site : BranchSite st c start) :
    site.target.signExtend 64 = (address start.toInt 6).signExtend 64 ↔
      site.displacement.toInt = 0 := by
  have lower : -(2 ^ 47 : Int) ≤ start.toInt := by simpa using BitVec.le_toInt start
  have fits := address_toInt start.toInt (extent := 6) lower site.upper 6 (by decide)
  have jump := site.jump
  constructor
  · intro h
    have e := congrArg BitVec.toInt h
    rw [BitVec.toInt_signExtend_of_le (by decide),
        BitVec.toInt_signExtend_of_le (by decide)] at e
    omega
  · intro h
    apply congrArg (BitVec.signExtend 64)
    apply BitVec.eq_of_toInt_eq
    omega

theorem read_branch (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (0x39#8) true source destination)
    (condition : Comparison) (left right : Word) (flags : BitVec 32)
    (leftRead : lookup state destination = some left) (rightRead : lookup state source = some right)
    (flagRead : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false)
    (branch : BranchSite state condition window.next) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run state = .ok () after ∧
      RegisterFrame {.rflags, .rip} state after ∧
      (after.regs.get? .rip = some ((address window.next.toInt 6).signExtend 64) ↔
        condition.evaluate left right = true ∨ branch.displacement.toInt = 0) := by
  obtain ⟨after, ran, target, frame⟩ :=
    fused_register_branch other extra vector state source destination window
      condition left right flags leftRead rightRead flagRead quiet branch
  refine ⟨after, ran, frame, ?_⟩
  rw [target]
  cases h : condition.evaluate left right <;> simp [same_address_iff branch]

theorem live_branch {T O P Q Y S G : Type} [DecidableEq Q]
    (inspect : View Q Y S) (s : Access.Readout (T ⊕ Row O P Q Y S) O G)
    {i j : O} (o : O) {x : S} {q : Q} {k : Y → S} {b : Book P Q Y} (p : P)
    (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inl (q,k)))
    (lib : s.slot j = some (.inr (.library b)))
    {rows : List Q} (fits : rows.length ≤ 2 ^ 64) (hx : q ∈ rows) (hy : (b p).1 ∈ rows)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (0x39#8) true source destination)
    (flags : BitVec 32)
    (leftRead : lookup state destination = some (index rows q))
    (rightRead : lookup state source = some (index rows (b p).1))
    (flagRead : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false)
    (branch : BranchSite state .equal window.next) (distinct : branch.displacement.toInt ≠ 0) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run state = .ok () after ∧
      RegisterFrame {.rflags, .rip} state after ∧
      LiveCalls.run inspect s (i,o,some p) =
        if after.regs.get? .rip = some ((address window.next.toInt 6).signExtend 64) then
          (some (j,k (b p).2),8) else (none,7) := by
  obtain ⟨after, fetched, frame, pc⟩ :=
    read_branch other extra vector state source destination window .equal _ _ flags
      leftRead rightRead flagRead quiet branch
  refine ⟨after, fetched, frame, ?_⟩
  rw [with_index inspect s o p task h lib fits hx hy]
  simp only [pc, distinct, or_false]

end Mettapedia.Machines.TIsa.LiveQuestionComparison
