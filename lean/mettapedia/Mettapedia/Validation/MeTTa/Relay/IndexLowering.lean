module

public import Mettapedia.Validation.MeTTa.Relay.BoundedEntry
public import Mettapedia.Machines.TIsa.WordScalar

/-! Inspect a submitted t-ISA program for a signed index decision. Only
the input port, instruction type, immediate and flow of the result matter.
This admits different temporary destinations; it does not emit code. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.IndexLowering

open Mettapedia.Machines.TIsa
open Mettapedia.Languages.MeTTa.Relay.IntegerMethod
open Mettapedia.Validation.MeTTa.Relay.IntegerRegion
open WordScalar

def extract (p : SourceSyntax.Program) : Option Word :=
  match p.regions, p.entry, p.body with
  | [], [⟨1,.u64,0⟩],
    .seq (.instruction (.compare .lessUnsigned .u64 dst 1 (.immediate n))) (.ret .completed src) =>
      if 0 < dst.val ∧ src = dst ∧ 0 ≤ n.toInt then some n else none
  | _,_,_ => none

theorem extracted {p : SourceSyntax.Program} {n : Word} (ok : extract p = some n)
    (r : WordExecution.Registers) :
    0 ≤ n.toInt ∧
    executeScalar r p.body = some (.returned .completed
      (booleanWord (Comparison.lessUnsigned.evaluate (r 1) n))) := by
  unfold extract at ok
  split at ok
  · rename_i dst word src h₁ h₂ h₃
    split at ok
    · rename_i h
      cases ok
      refine ⟨h.2.2, ?_⟩
      rw [h₃, h.2.1]
      simp [executeScalar,SourceSyntax.Instruction.destination?,SourceSyntax.Instruction.reads,
        ScalarInstructions.evaluate,ScalarInstructions.compareWords,ScalarInstructions.narrow]
    · contradiction
  · contradiction

variable {H : Type} [DecidableEq H]

def accepted (d : Source H) (q : Region H) (h : H) (p : SourceSyntax.Program) : Bool :=
  match extract p, d h with
  | some n, some (1,e) =>
    q.any (fun row => decide (row.1 = h)) && accepts d q && same e (BoundedEntry.test n.toInt)
  | _,_ => false

theorem scalar_exact {d : Source H} {q : Region H} {h : H} {p : SourceSyntax.Program}
    (ok : accepted d q h p = true) (r : WordExecution.Registers) (fuel : ℕ) :
    ∃ b, executeScalar r p.body = some (.returned .completed (booleanWord b)) ∧
      deliver d q (fuel+1) h [.num (r 1).toInt] = some (.num (if b then 1 else 0)) := by
  unfold accepted at ok
  split at ok
  · rename_i n body image entry
    simp only [Bool.and_eq_true, same_iff] at ok
    obtain ⟨len,executed⟩ := extracted image r
    refine ⟨_, executed, ?_⟩
    rw [deliver_exact ok.1.2, Mettapedia.Machines.RegisterCode.nodeAnswer]
    rw [ok.2] at entry
    simp [library,semantics,entry,Mettapedia.Machines.RegisterCode.eval,
      Mettapedia.Machines.RegisterCode.evalList,BoundedEntry.test,exactOp,arithmetic,
      BoundedEntry.unsigned _ _ len,BoundedEntry.legal]
    split_ifs <;> simp_all
    omega
  · contradiction

/-- All input words and all initial states. Equality covers the status
and the returned Boolean, not only the case when the test succeeds. -/
theorem exact_result {d : Source H} {q : Region H} {h : H} {p : SourceSyntax.Program}
    (ok : accepted d q h p = true) (s : WordExecution.State) (fuel : ℕ) :
    ∃ b regs, WordExecution.execute s p.body =
      .returned .completed (booleanWord b) { s with registers := regs } ∧
      deliver d q (fuel+1) h [.num (s.registers 1).toInt] = some (.num (if b then 1 else 0)) := by
  obtain ⟨b, exec, value⟩ := scalar_exact ok s.registers fuel
  obtain ⟨regs, machine⟩ := execute_agrees _ s _ exec
  exact ⟨b,regs,machine,value⟩

namespace Controls

def decision (cmp : Comparison) (dst src : SourceSyntax.Reg) : SourceSyntax.Program :=
  ⟨[],[⟨1,.u64,0⟩],.seq (.instruction (.compare cmp .u64 dst 1 (.immediate 2))) (.ret .completed src)⟩

theorem moved : extract (decision .lessUnsigned 5 5) = some 2 := by decide
theorem not_signed : extract (decision .lessSigned 5 5) = none := by decide
theorem wrong_output : extract (decision .lessUnsigned 5 2) = none := by decide

end Controls

end Mettapedia.Validation.MeTTa.Relay.IndexLowering
