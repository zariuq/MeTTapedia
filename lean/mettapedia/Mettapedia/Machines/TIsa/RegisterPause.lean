module

public import Mettapedia.Machines.TIsa.RegisterLoop

/-!
# Splitting a register loop across a real save and reload

The first visit publishes the arguments of the next unpaid equation.
Between visits any register may be lost. Supply the frame base and the
second allowance, load the saved words, and the second visit agrees
with the single run on the sum. The only memory difference is the
private spill. The theorem names the bytes that may change.

For a new equation after the pause, use `pause_resume` instead. A
definition change can invalidate the comparison with the single run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution WordLiveness CarriedFrame PreparedFrameAccess

variable {d : Funding.Grade} {s pending : State} {e : SelfTailBackEdge.Equation}
    {c : Convention} {slot : Reg → ℕ} {offset width : ℕ}

theorem extend_pending {code : Stmt} (free : independent code)
    (h : Valid s) (stop : run d code s h = .continuing pending)
    {b : Word} (more : s.budget.toNat ≤ b.toNat) :
    ∃ hp : Valid (regrant b pending),
      run d code (regrant b pending) hp = run d code (regrant b s) (h.regrant more) := by
  obtain ⟨p,_⟩ := paused d _ stop
  have hp := p.valid.regrant (b := b) (by rwa [p.budget])
  have combined := resumed d code free h more
  rw [stop] at combined
  change entry d code (regrant b pending) = _ at combined
  exact ⟨hp,(entry_valid d code hp).symm.trans combined⟩

abbrev refreshed (saved : State) (regs : Registers) (b : Word) : State :=
  {saved with registers := regs, budget := b}

/-- Agreement of closed outcomes includes the exit tag, payload,
receipt and complete storage. At another pause it also includes all
the new live arguments. -/
theorem split_register_call (keep : Carried e) (free : independent e.body)
    (privateBytes : registersOnly e.body) (h : Valid s)
    (stop : run d e.body s h = .continuing pending)
    (layout : FrameLayout c pending offset width)
    (fits : Fits c slot width e.staged)
    (extra : Word) (room : s.budget.toNat + extra.toNat < 2 ^ 64) :
    ∃ saved,
      execute pending (save c slot e.staged) = .continuing saved ∧
      Spill c slot offset e.staged pending saved ∧
      ∀ regs : Registers, regs c.pointer = pending.registers c.pointer →
        ∃ loaded, execute (refreshed saved regs (s.budget + extra))
          (reload c slot e.staged) = .continuing loaded ∧
        ∃ ok : Valid loaded, Observes e.staged.toFinset
          ((run d e.body (regrant (s.budget + extra) s) (h.regrant (raised room))).map
            (withMemory saved.memory))
          (run d e.body loaded ok) := by
  let b := s.budget + extra
  obtain ⟨paid,later⟩ := extend_pending free h stop (raised room)
  obtain ⟨saved,writes,spill⟩ := save_runs layout fits
  refine ⟨saved,writes,spill,?_⟩
  intro regs base
  obtain ⟨whereTo,retained,valid⟩ := ready layout spill regs base b paid
  obtain ⟨loaded,reads,agree,_⟩ := reload_agrees fits spill whereTo retained
  have ok : Valid loaded := by
    rw [Valid, ← agree.spent, ← agree.budget]
    exact valid
  refine ⟨loaded,reads,ok,?_⟩
  rw [← later, ← register_run saved.memory d e.body privateBytes _ paid]
  apply run_agrees d keep _ _ ok
  exact ⟨⟨spill.regions.symm.trans agree.regions, spill.frame.symm.trans agree.frame,
    agree.memory, agree.budget, spill.spent.symm.trans agree.spent⟩,agree.registers⟩

end Mettapedia.Machines.TIsa.FundedLoop
