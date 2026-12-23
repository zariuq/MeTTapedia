module

public import Mettapedia.Validation.MeTTa.Relay.IntegerRegion
public import Mettapedia.Machines.TIsa.X86LiveTrials

/-!
# Index admission at three boundaries

A nonnegative signed length allows a single unsigned comparison on
machine words, even for a negative index. The return value of an
independently reviewed Relay guard and the separating exits of the
comparison layout express the very same proposition. No memory access
or complete executable is certified by this test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.BoundedEntry

open Mettapedia.Languages.MeTTa.Relay.IntegerMethod
open Mettapedia.Machines.RegisterCode Mettapedia.Machines.TIsa
open Mettapedia.Validation.MeTTa.Relay.IntegerRegion

def legal (i n : Word) : Prop := 0 ≤ i.toInt ∧ i.toInt < n.toInt

theorem unsigned (i n : Word) (length : 0 ≤ n.toInt) :
    Comparison.lessUnsigned.evaluate i n = true ↔ legal i n := by
  have hi := i.isLt
  have hn := n.isLt
  simp only [Comparison.evaluate, decide_eq_true_eq, BitVec.lt_def, legal,
    BitVec.toInt_eq_toNat_cond] at *
  norm_num at *
  split_ifs at * <;> omega

variable {H : Type}

def test (bound : ℤ) : Body H :=
  .ite (.op .lt [.slot 0,.lit 0]) (.lit 0)
    (.ite (.op .lt [.slot 0,.lit bound]) (.lit 1) (.lit 0))

theorem source (d : Source H) (h : H) (i n : Word) (fuel : ℕ)
    (entry : d h = some (1,test n.toInt)) :
    nodeAnswer (semantics (library d)) (fuel+1) h [.num i.toInt] = some (.num 1) ↔
      legal i n := by
  simp [nodeAnswer, library, semantics, entry, eval, evalList, test, exactOp, arithmetic, legal]
  split_ifs <;> simp_all

theorem reviewed [DecidableEq H] {d : Source H} {p : Region H} {h : H}
    (i n : Word) (fuel : ℕ) (length : 0 ≤ n.toInt)
    (entry : d h = some (1,test n.toInt)) (ok : accepts d p = true) :
    deliver d p (fuel+1) h [.num i.toInt] = some (.num 1) ↔
      Comparison.lessUnsigned.evaluate i n = true := by
  rw [deliver_exact ok, source d h i n fuel entry,unsigned i n length]

open _root_.X86Registers X86RegisterRefinement X86Execution X86PreparedCompare
open LiveQuestionComparison.Trials
local instance : MemoryPrimitives := X86Memory.ordinary

theorem exit_readout [DecidableEq H] {d : Source H} {p : Region H} {h : H}
    (i n : Word) (fuel : ℕ) (length : 0 ≤ n.toInt)
    (entry : d h = some (1,test n.toInt)) (ok : accepts d p = true)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    let state := before .lessUnsigned true i n
    ∃ after, (X86FuelPrefix.fetches 2).run state = .ok () after ∧
      RegisterFrame {.rflags, .rip} state after ∧
      (after.regs.get? .rip = some (4105#64) ↔
       deliver d p (fuel+1) h [.num i.toInt] = some (.num 1)) := by
  obtain ⟨after, fetched, frame, pc⟩ := exits .lessUnsigned true i n other extra vector
  exact ⟨after,fetched,frame,by simp [pc, reviewed i n fuel length entry ok]⟩

/-- The nonnegative-length premise is sharp even if the caller only
observes the decision, rather than a witness of index membership. -/
theorem all_indices_iff (n : Word) :
    (∀ i, Comparison.lessUnsigned.evaluate i n = true ↔ legal i n) ↔ 0 ≤ n.toInt := by
  refine ⟨fun all => ?_,fun hn i => unsigned i n hn⟩
  have zero := all 0
  simp only [Comparison.evaluate, decide_eq_true_eq, BitVec.lt_def, legal,
    BitVec.toInt_eq_toNat_cond] at zero ⊢
  norm_num at zero ⊢
  split_ifs at * <;> omega

theorem index_iff (i n : Word) :
    legal i n ↔ ∃ j : Fin n.toInt.toNat, (j.val : ℤ) = i.toInt := by
  constructor
  · intro h
    unfold legal at h
    exact ⟨⟨i.toInt.toNat, by omega⟩, by simp [h.1]⟩
  · rintro ⟨j,h⟩
    unfold legal
    have := j.isLt
    omega

theorem missing_lower_bound :
    Comparison.lessSigned.evaluate (-1#64) 2 = true ∧
    Comparison.lessUnsigned.evaluate (-1#64) 2 = false := by decide

def pairSource : Source ℕ := fun h => if h = 0 then some (1, test 2) else none

def pairPlan : Region ℕ :=
  [(0,1,[.iteOp .lt [.reg 0,.lit 0] [.ret (.lit 0)]
    [.iteOp .lt [.reg 0,.lit 2] [.ret (.lit 1)] [.ret (.lit 0)]]])]

theorem pairAccepted : accepts pairSource pairPlan = true := by
  simp [accepts, pairSource, pairPlan, agrees, inspect, Mettapedia.Validation.MeTTa.Relay.IntegerRegion.get, locals]
  decide

end Mettapedia.Validation.MeTTa.Relay.BoundedEntry
