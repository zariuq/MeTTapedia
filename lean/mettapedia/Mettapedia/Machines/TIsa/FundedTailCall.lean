module

public import Mettapedia.Machines.TIsa.FundedBackEdge
public import Mettapedia.Machines.TIsa.SelfTailBackEdge

/-!
# Keeping the arguments of a self call in place

An ordinary call reads the staged arguments, creates a fresh activation
and consults the current equation. A loop between polls can instead
carry those values in the very same registers. In particular there is no
need to reserve a loop counter, copy the parameters or keep a Boolean
for the back edge.

The test is on the equation. It requires its staged arguments in the
parameter registers and the backward liveness test of `WordLiveness`.
The conclusion concerns the ordinary call semantics, with no premise
about the outcome of an individual call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution WordLiveness
open SelfTailBackEdge (Equation call callSegment enter bindRegs)

/-- The next arguments already occupy the parameter registers. -/
structure Carried (e : Equation) : Prop where
  placed : e.staged = e.params
  live : liveBefore e.body e.staged.toFinset ⊆ e.params.toFinset

/-- The check is finite, including for an equation using every register. -/
def carries (e : Equation) : Bool :=
  e.staged == e.params && decide (liveBefore e.body e.staged.toFinset ⊆ e.params.toFinset)

theorem carries_iff (e : Equation) : carries e = true ↔ Carried e := by
  simp only [carries, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.placed,h.live⟩⟩

theorem bind_self (regs : Registers) (ks : List Reg) :
    bindRegs regs (ks.zip (ks.map regs)) = regs := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.zip_cons_cons, SelfTailBackEdge.bindRegs_cons, Function.update_eq_self]
    exact ih

variable {e : Equation} {World : Type} (program : World → Option Equation) (world : World)
    (junk : Registers) (d : Funding.Grade)

theorem enter_agrees (admitted : Carried e) {s t : State}
    (same : Agree e.staged.toFinset s t) :
    Agree e.params.toFinset (enter junk e e s) t := by
  refine ⟨⟨same.regions,same.frame,same.memory,same.budget,same.spent⟩,?_⟩
  intro r hr
  have carry := same.registers r (by rwa [admitted.placed])
  change bindRegs junk (e.params.zip (e.staged.map s.registers)) r = t.registers r
  rw [admitted.placed, SelfTailBackEdge.bindRegs_bound junk s.registers _ r,
    bind_self, carry]
  rw [List.map_fst_zip (by simp)]
  exact List.mem_toFinset.mp hr

/-- A fixed program is needed only during this visit. A subsequent
visit may use a different program and fresh registers. -/
theorem round (admitted : Carried e) (current : program world = some e)
    (next : Equation → State → Flow) (later : State → Flow)
    {s t : State} (same : Agree e.staged.toFinset s t)
    (cont : ∀ a b, Agree e.staged.toFinset a b → Observes e.staged.toFinset (next e a) (later b)) :
    Observes e.staged.toFinset (call program world junk d.units next e s)
      ((execute t (.seq (.fund d.units) e.body)).thenContinue later) := by
  rw [call,current,execute_seq,execute_fund,SelfTailBackEdge.thenContinue_assoc]
  apply SelfTailBackEdge.then_observes (statement_observes (.fund d.units) _ s t same)
  intro paid paid' agree
  exact SelfTailBackEdge.then_observes
    (SelfTailBackEdge.dead_of_liveBefore admitted.live _ _ (enter_agrees junk admitted agree)) cont

/-- Finite expansion of ordinary calls stopped at the first unaffordable
entry. The world is consulted at each actual call. -/
def calls : ℕ → Equation → State → Flow
  | 0, _, s => .continuing s
  | n+1, caller, s =>
    if d.units.toNat ≤ credit s then
      call program world junk d.units (calls n) caller s
    else .continuing s

theorem calls_visit (admitted : Carried e) (current : program world = some e) (n : ℕ)
    {s t : State} (same : Agree e.staged.toFinset s t) :
    Observes e.staged.toFinset (calls program world junk d n e s) (visit d e.body n t) := by
  induction n generalizing s t with
  | zero => exact .continuing same
  | succ n ih =>
    have equal : credit s = credit t := by rw [credit, credit, same.budget, same.spent]
    rw [calls, visit, equal]
    split
    · exact round program world junk d admitted current _ _ same fun _ _ h => ih h
    · exact .continuing same

/-- Any sufficient finite expansion of the original calls gives the
same result as the single-measure loop. This includes the pending
arguments of a suspended call and the exact receipt on every exit. -/
theorem carries_calls (admitted : Carried e) (current : program world = some e)
    (n : ℕ) {s t : State} (same : Agree e.staged.toFinset s t)
    (h : Valid t) (limit : credit t / d.units.toNat ≤ n) :
    Observes e.staged.toFinset (calls program world junk d n e s) (run d e.body t h) := by
  rw [← enough d e.body n t h limit]
  exact calls_visit program world junk d admitted current n same

theorem strict_calls (admitted : Carried e) (current : program world = some e)
    (n : ℕ) {s t : State} (same : Agree e.staged.toFinset s t) :
    Observes e.staged.toFinset
      (callSegment program world junk d.units n e s) (strict d e.body (n+1) t) := by
  induction n generalizing s t with
  | zero =>
    rw [callSegment, strict]
    exact round program world junk d admitted current _ _ same fun _ _ x => .continuing x
  | succ n ih =>
    rw [callSegment, strict]
    exact round program world junk d admitted current _ _ same fun _ _ x => ih x

/-- In a host that reports exhaustion, closing a pause recovers the
unmodified call semantics including the first failed debit. -/
theorem carries_segment (admitted : Carried e) (current : program world = some e)
    (n : ℕ) {s t : State} (same : Agree e.staged.toFinset s t)
    (h : Valid t) (limit : credit t / d.units.toNat ≤ n) :
    Observes e.staged.toFinset
      (callSegment program world junk d.units n e s) (close (run d e.body t h)) := by
  rw [← strict_eq d e.body n t h limit]
  exact strict_calls program world junk d admitted current n same

end Mettapedia.Machines.TIsa.FundedLoop
