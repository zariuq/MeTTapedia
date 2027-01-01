module

public import Mettapedia.Machines.TIsa.WordExecution

/-!
# A back edge bounded by the remaining allowance

A program spends only through FUND. Its budget stays fixed, and even a
nested loop can only reduce the remaining allowance. Requiring a positive
debit at each entry therefore gives a well-founded loop without a second
index, bound or continuation register.

A pause sits *before* an entry that cannot be paid for. A return from
inside the body, including a failed inner debit, leaves immediately.
This distinction makes a pause resumable without replaying the body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

def Valid (s : State) : Prop := s.spent.toNat ≤ s.budget.toNat

def credit (s : State) : ℕ := s.budget.toNat - s.spent.toNat

/-- Monotonicity of the receipt at a fixed budget. -/
structure Paid (s t : State) : Prop where
  budget : t.budget = s.budget
  spent : s.spent.toNat ≤ t.spent.toNat
  valid : Valid t

theorem Paid.refl {s : State} (h : Valid s) : Paid s s := ⟨rfl,le_rfl,h⟩

theorem Paid.trans {s t u : State} (i : Paid s t) (j : Paid t u) : Paid s u :=
  ⟨j.budget.trans i.budget, i.spent.trans j.spent, j.valid⟩

theorem Paid.weaken {s t : State} (p : Paid s t) : credit t ≤ credit s := by
  unfold credit
  rw [p.budget]
  exact Nat.sub_le_sub_left p.spent _

def pay (s : State) (d : BitVec 32) : State :=
  {s with spent := s.spent + d.zeroExtend 64}

theorem extend (d : BitVec 32) : (d.zeroExtend 64).toNat = d.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := d.isLt; omega)]

theorem charged {s : State} (d : BitVec 32) (fits : d.toNat ≤ credit s)
    (h : Valid s) : Paid s (pay s d) ∧ credit (pay s d) + d.toNat = credit s := by
  have room := s.budget.isLt
  unfold Valid at h
  unfold credit at *
  have sum : (pay s d).spent.toNat = s.spent.toNat + d.toNat := by
    change (s.spent + d.zeroExtend 64).toNat = _
    rw [BitVec.toNat_add, extend, Nat.mod_eq_of_lt (by omega)]
  have same : (pay s d).budget = s.budget := rfl
  refine ⟨⟨same, by omega, ?_⟩, ?_⟩
  · rw [Valid, same, sum]
    omega
  · rw [same, sum]
    omega

theorem debit {s : State} (d : BitVec 32) (h : Valid s) :
    fund s d = if d.toNat ≤ credit s then .continuing (pay s d)
      else fail .exhausted s := by
  have rest : s.budget - s.spent < d.zeroExtend 64 ↔ credit s < d.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le h, extend]
    rfl
  simp only [fund_eq, rest, pay]
  split <;> split <;> first | rfl | omega

/-- Loads, stores and arithmetic can return early. None can mint fuel. -/
theorem instruction_paid (s : State) (h : Valid s) (i : Instr) :
    Paid s (execute s (.instruction i)).after := by
  rw [execute_instruction]
  cases outcome : instruction s i with
  | error => exact Paid.refl h
  | ok t =>
    change Paid s t
    cases i <;> simp only [instruction, scalarInstruction] at outcome <;>
      (repeat' split at outcome) <;> cases outcome <;> exact ⟨rfl, le_rfl, h⟩

theorem then_paid {s : State} {f : Flow} (first : Paid s f.after)
    (next : State → Flow) (second : ∀ t, Valid t → Paid t (next t).after) :
    Paid s (f.thenContinue next).after := by
  cases f with
  | continuing t => exact first.trans (second t first.valid)
  | returned => exact first

theorem guard_paid (s : State) (h : Valid s) (guard : Option Reg)
    (next : State → Flow) (second : ∀ t, Valid t → Paid t (next t).after) :
    Paid s (continueLoop s guard next).after := by
  cases guard with
  | none => exact second s h
  | some r =>
    rw [continueLoop_some]
    split
    · exact second s h
    · split <;> exact Paid.refl h

theorem loop_paid (body : State → Flow)
    (step : ∀ s, Valid s → Paid s (body s).after)
    (idx : Reg) (guard : Option Reg) (n : ℕ) (s : State) (h : Valid s) :
    Paid s (loop body idx guard n s).after := by
  induction n generalizing s with
  | zero => exact Paid.refl h
  | succ n ih =>
    rw [loop_succ]
    apply guard_paid _ h
    intro t ht
    apply then_paid (step t ht)
    intro u hu
    apply guard_paid _ hu
    intro v hv
    let w := v.write idx (v.registers idx + 1)
    have carry : Paid v w := ⟨rfl, le_rfl, hv⟩
    exact carry.trans (ih w carry.valid)

theorem execute_paid (body : Stmt) (s : State) (h : Valid s) :
    Paid s (execute s body).after := by
  induction body generalizing s with
  | skip | ret => exact Paid.refl h
  | instruction i => exact instruction_paid s h i
  | seq a b ia ib =>
    rw [execute_seq]
    exact then_paid (ia s h) _ ib
  | branch c a b ia ib =>
    rw [execute_branch]
    split
    · exact ia _ h
    · split
      · exact ib _ h
      · exact Paid.refl h
  | fund d =>
    rw [execute_fund, debit d h]
    split
    · exact (charged d ‹_› h).1
    · exact Paid.refl h
  | counted i b cap body ih =>
    rw [execute_counted]
    split
    · exact Paid.refl h
    · have set : Paid s (s.write i 0) := ⟨rfl, le_rfl, h⟩
      exact set.trans (loop_paid _ ih _ _ _ _ set.valid)
  | early i b c cap body ih =>
    rw [execute_early]
    split
    · exact Paid.refl h
    · have set : Paid s (s.write i 0) := ⟨rfl, le_rfl, h⟩
      exact set.trans (loop_paid _ ih _ _ _ _ set.valid)

end Mettapedia.Machines.TIsa.FundedLoop
