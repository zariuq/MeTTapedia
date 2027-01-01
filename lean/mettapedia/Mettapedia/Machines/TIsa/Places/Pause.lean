module

public import Mettapedia.Machines.TIsa.Places.Save
public import Mettapedia.Machines.TIsa.RegisterPause

/-!
# Where a paused loop keeps its arguments

We give two representations of the very same suspended call. A short
pause can keep operands in their current places when the continuation
preserves the dependencies. Across a destructive handoff the private
frame produced by the actual save statement can serve directly as a
layout. No target register or condition code must survive that handoff.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution WordLiveness FundedLoop

variable {P F : Type*} {m n : Machine P F} {L : Layout P F}
    {d : Funding.Grade} {s pending : State} {e : SelfTailBackEdge.Equation}

/-- Resuming through current places is indistinguishable from a single
larger grant, including the case of pausing again. -/
theorem resume (keep : Carried e) (free : independent e.body)
    (h : Valid s) (stop : run d e.body s h = .continuing pending)
    (available : Holds L pending m e.staged.toFinset)
    (mem : m.memory = pending.memory) (b : Word) (more : s.budget.toNat ≤ b.toNat) :
    ∃ hp : Valid (readback (regrant b pending) L m),
      Observes e.staged.toFinset (run d e.body (regrant b s) (h.regrant more))
        (run d e.body (readback (regrant b pending) L m) hp) := by
  obtain ⟨credit,eq⟩ := extend_pending free h stop more
  have good : Holds L (regrant b pending) m e.staged.toFinset := available
  refine ⟨credit,?_⟩
  rw [← eq]
  exact run_agrees d keep (good.agree mem) credit credit

/-- A handoff can destroy a declared set of flags and registers.
Saving the endangered operands suffices for *every* such handoff. -/
theorem saved_resume [DecidableEq P] [DecidableEq F] (keep : Carried e)
    (free : independent e.body) (h : Valid s)
    (stop : run d e.body s h = .continuing pending)
    (available : Holds L pending m e.staged.toFinset) (mem : m.memory = pending.memory)
    (ks : Finset (Key P F)) (scratch : Reg → P)
    (distinct : Set.InjOn scratch (risk L m e.staged.toFinset ks : Set Reg))
    (fresh : ∀ r ∈ risk L m e.staged.toFinset ks,
      ∀ v ∈ e.staged.toFinset, Key.reg (scratch r) ∉ (L v).uses m)
    (usable : ∀ r ∈ risk L m e.staged.toFinset ks, Key.reg (scratch r) ∉ ks)
    (noMemory : ∀ i, Key.byte i ∉ ks) :
    ∃ B q, save scratch (order (risk L m e.staged.toFinset ks)) L m = some (B,q) ∧
      ∀ n : Machine P F, Writes q n ks → ∀ (b : Word) (more : s.budget.toNat ≤ b.toNat),
        ∃ hp : Valid (readback (regrant b pending) B n),
          Observes e.staged.toFinset (run d e.body (regrant b s) (h.regrant more))
            (run d e.body (readback (regrant b pending) B n) hp) := by
  obtain ⟨B,q,copies,kept,_,_,_,survives⟩ := save_risk available distinct fresh usable
  refine ⟨B,q,copies,?_⟩
  intro target handoff b more
  have same : q.memory = target.memory := funext fun i => handoff (.byte i) (noMemory i)
  exact resume keep free h stop (survives target handoff) (same.symm.trans (kept.trans mem)) b more

open PreparedFrameAccess

variable [DecidableEq P] [DecidableEq F]
    {c : Convention} {slot : Reg → ℕ} {offset width : ℕ}

/-- The addresses here are the saved addresses. A returning caller can
supply an entirely different register file. -/
def parked (c : Convention) (slot : Reg → ℕ) (offset : ℕ) (saved : State) : Layout P F :=
  fun r => bytesAt (CarriedFrame.address c slot saved offset r) 8

theorem spill_ready {saved : State} {rs : List Reg}
    (spilled : CarriedFrame.Spill c slot offset rs pending saved)
    (data : m.memory = saved.memory) : Holds (parked c slot offset saved) pending m rs.toFinset := by
  intro r hr
  change readNumber m.memory _ 8 = _
  rw [data]
  exact spilled.stored r (List.mem_toFinset.mp hr)

/-- Long handoff for a register-only body. The reserved spill cells are
visible on both sides. No equality is asserted with a program that reads
unreserved frame data after the caller has overwritten it. -/
theorem frame_resume (keep : Carried e) (free : independent e.body)
    (privateBytes : registersOnly e.body) (h : Valid s)
    (stop : run d e.body s h = .continuing pending)
    (layout : FrameLayout c pending offset width)
    (fits : CarriedFrame.Fits c slot width e.staged) :
    ∃ saved, execute pending (CarriedFrame.save c slot e.staged) = .continuing saved ∧
      CarriedFrame.Spill c slot offset e.staged pending saved ∧
      ∀ m : Machine P F, m.memory = saved.memory →
      ∀ (b : Word) (more : s.budget.toNat ≤ b.toNat),
        ∃ hp : Valid (readback (regrant b saved) (parked c slot offset saved) m),
          Observes e.staged.toFinset
            ((run d e.body (regrant b s) (h.regrant more)).map (withMemory saved.memory))
            (run d e.body (readback (regrant b saved) (parked c slot offset saved) m) hp) := by
  obtain ⟨saved,writes,spill⟩ := CarriedFrame.save_runs layout fits
  refine ⟨saved,writes,spill,?_⟩
  intro target data b more
  obtain ⟨paid,later⟩ := extend_pending free h stop more
  have ok : Valid (readback (regrant b saved) (parked c slot offset saved) target) := by
    change saved.spent.toNat ≤ b.toNat
    rw [spill.spent]
    exact paid
  have placed := spill_ready spill data
  refine ⟨ok,?_⟩
  rw [← later, ← register_run saved.memory d e.body privateBytes _ paid]
  apply run_agrees d keep _ _ ok
  refine ⟨⟨spill.regions.symm,spill.frame.symm,data.symm,rfl,spill.spent.symm⟩,?_⟩
  intro r hr
  change pending.registers r =
    (((parked c slot offset saved r).get target).getD 0)
  rw [placed r hr]
  rfl

end Mettapedia.Machines.TIsa.Places
