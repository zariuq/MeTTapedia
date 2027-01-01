module

public import Mettapedia.Machines.TIsa.CarriedFrame
public import Mettapedia.Machines.TIsa.FundedTailCall

/-!
# Pausing a register loop and returning through the general frame

Only suspension writes the pending arguments. A host may then clobber
the working registers, grant a new allowance or change the definition.
Reloading uses the ordinary slot reader. The saved frame is private.
Only its live slots have to survive until the reader returns.

Revalidation at re-entry concerns the equation *now* in the space.
A different equation receives the saved arguments through ordinary
call entry. Its body and its parameter registers may both be different.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution WordLiveness PreparedFrameAccess CarriedFrame
open SelfTailBackEdge (Equation callSegment)

variable {World : Type} {s t : State} {c : Convention} {slot : Reg → ℕ}
    {width offset : ℕ} {e : Equation} {d : Funding.Grade}

/-- Restore the caller-facing input state for the specification. All
storage (including the receipt) is that of the resumed machine. -/
def withArgs (fresh : State) (args : Registers) : State :=
  {fresh with registers := args}

/-- On resumption use a direct loop only for a still current, admitted
self call. A miss takes the ordinary call path on the same state. -/
def reenter (program : World → Option Equation) (world : World) (junk : Registers)
    (price : Funding.Grade) (caller : Equation) (initial : State) (valid : Valid initial) : Flow :=
  if program world = some caller ∧ carries caller = true then
    close (run price caller.body initial valid)
  else
    callSegment program world junk price.units (credit initial / price.units.toNat) caller initial

theorem reenter_observes (program : World → Option Equation) (world : World)
    (junk : Registers) (price : Funding.Grade) (caller : Equation)
    (valid : Valid t) (agree : Agree caller.staged.toFinset s t) :
    Observes ((program world).getD caller).staged.toFinset
      (callSegment program world junk price.units (credit s / price.units.toNat) caller s)
      (reenter program world junk price caller t valid) := by
  have same : credit s = credit t := by rw [credit, credit, agree.budget, agree.spent]
  unfold reenter
  split
  · rename_i h
    rw [h.1, Option.getD_some]
    exact carries_segment program world junk price ((carries_iff _).mp h.2) h.1 _ agree valid
      (by rw [same])
  · rw [same]
    exact SelfTailBackEdge.callSegment_congr program world junk price.units _ _ _ agree

/-- Only the addressed bytes of saved arguments are retained across the poll.
Unrelated bytes and the host's new budget need not be the same. -/
def Retained (c : Convention) (slot : Reg → ℕ) (offset : ℕ) (live : List Reg)
    (saved fresh : State) : Prop :=
  ∀ r ∈ live, fresh.word (address c slot fresh offset r) =
    saved.word (address c slot saved offset r)

theorem reload_agrees {live : List Reg} (fits : Fits c slot width live)
    (stored : Spill c slot offset live s t) {fresh : State}
    (layout : FrameLayout c fresh offset width) (retained : Retained c slot offset live t fresh) :
    ∃ actual,
      execute fresh (reload c slot live) = .continuing actual ∧
      Agree live.toFinset (withArgs fresh s.registers) actual ∧
      ∀ r ∉ live, actual.registers r = fresh.registers r := by
  have saved : Saved c slot offset live s.registers fresh :=
    fun r hr => (retained r hr).trans (stored.stored r hr)
  obtain ⟨actual, reads, store, on, off⟩ := reload_runs layout fits _ saved
  exact ⟨actual, reads, ⟨⟨store.regions, store.frame, store.memory, store.budget, store.spent⟩,
    fun r hr => (on r (List.mem_toFinset.mp hr)).symm⟩, off⟩

/-- **An unpaid entry and a return in any later world.** Saving the frame
is an actual t-ISA store program, and the general reader is an actual load
program. The ordinary calls see the original arguments even if every
working register was overwritten between these two programs. -/
theorem pause_resume {initial pending : State}
    (valid : Valid initial)
    (pause : run d e.body initial valid = .continuing pending)
    (layout : FrameLayout c pending offset width)
    (fits : Fits c slot width e.staged) :
    credit pending < d.units.toNat ∧
    ∃ saved,
      execute pending (save c slot e.staged) = .continuing saved ∧
      Spill c slot offset e.staged pending saved ∧
      ∀ fresh, FrameLayout c fresh offset width →
        Retained c slot offset e.staged saved fresh → Valid fresh →
        ∃ loaded, execute fresh (reload c slot e.staged) = .continuing loaded ∧
        ∃ ok : Valid loaded, ∀ (program : World → Option Equation) world junk,
          Observes ((program world).getD e).staged.toFinset
            (callSegment program world junk d.units (credit fresh / d.units.toNat) e
              (withArgs fresh pending.registers))
            (reenter program world junk d e loaded ok) := by
  obtain ⟨saved,ran,spill⟩ := save_runs layout fits
  refine ⟨(paused d e.body pause).2,saved,ran,spill,?_⟩
  intro fresh next retained grant
  obtain ⟨loaded,actual,same,_⟩ := reload_agrees fits spill next retained
  have ok : Valid loaded := by
    rw [Valid, ← same.spent, ← same.budget]
    exact grant
  refine ⟨loaded,actual,ok,?_⟩
  intro program world junk
  exact reenter_observes program world junk d e ok same

/-- When just the registers and budget are replaced the general reader
is ready again as soon as the frame pointer is put back. -/
theorem ready {live : List Reg} (layout : FrameLayout c s offset width)
    (spill : Spill c slot offset live s t)
    (regs : Registers) (base : regs c.pointer = s.registers c.pointer)
    (allowance : Word) (valid : s.spent.toNat ≤ allowance.toNat) :
    let fresh := {t with registers := regs, budget := allowance}
    FrameLayout c fresh offset width ∧ Retained c slot offset live t fresh ∧ Valid fresh := by
  have l := spill.layout layout
  refine ⟨⟨l.frames, ?_,l.alignedOffset,l.displacementFits⟩,fun _ _ => rfl,?_⟩
  · change (regs c.pointer).toNat = _
    rw [base, ← spill.registers]
    exact l.pointer
  · change t.spent.toNat ≤ allowance.toNat
    rwa [spill.spent]

end Mettapedia.Machines.TIsa.FundedLoop
