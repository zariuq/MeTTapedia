module

public import Mettapedia.Machines.TIsa.RegisterPause
public import Mettapedia.Machines.TIsa.BinaryOperand

/-!
# Composing funded loops and immediate operations

A closed block has a run and a proof that every exit keeps a valid
receipt. An open block has a successor at the next entry of a loop.
It can invoke that successor only on states reachable without minting
credit. LEAVE bypasses it. Both forms use the word machine's existing
`Flow`. A target may implement the two successors by two labels.

The finite expansion used in the definition of a loop is invisible in
its one-step equation. In particular there is no bound register.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

structure Block where
  run : State → Flow
  paid : ∀ s, Valid s → Paid s (run s).after

namespace Block

def ofStmt (code : Stmt) : Block := ⟨(execute · code), execute_paid code⟩

def immediate (op : BinaryOperand.Op) (dst left : Reg) (k : Word) : Block where
  run := BinaryOperand.run op dst left (.immediate k)
  paid s h := by
    unfold BinaryOperand.run
    cases op.apply (s.registers left) (BinaryOperand.value s (.immediate k)) <;>
      exact ⟨rfl,le_rfl,h⟩

def seq (x y : Block) : Block where
  run s := (x.run s).thenContinue y.run
  paid s h := then_paid (x.paid s h) _ y.paid

def branch (c : Reg) (yes no : Block) : Block where
  run s :=
    if s.registers c = 1 then yes.run s
    else if s.registers c = 0 then no.run s
    else fail .invalidInput s
  paid s h := by
    split
    · exact yes.paid s h
    · split
      · exact no.paid s h
      · exact Paid.refl h

def counted (i n : Reg) (guard : Option Reg) (cap : BitVec 32) (body : Block) : Block where
  run s :=
    if cap.toNat < (s.registers n).toNat then fail .unsupported s
    else loop body.run i guard (s.registers n).toNat (s.write i 0)
  paid s h := by
    split
    · exact Paid.refl h
    · have set : Paid s (s.write i 0) := ⟨rfl,le_rfl,h⟩
      exact set.trans (loop_paid _ body.paid _ _ _ _ set.valid)

@[ext] theorem ext {x y : Block} (same : ∀ s, x.run s = y.run s) : x = y := by
  cases x
  cases y
  congr
  exact funext same

end Block

/-- Only next-entry continuations can recirculate. Congruence is
restricted to states reachable at no increase in credit. -/
structure OpenBlock where
  plug : Block → Block
  local_to : ∀ (s : State), Valid s → ∀ x y : Block,
    (∀ t, Paid s t → x.run t = y.run t) → (plug x).run s = (plug y).run s

namespace OpenBlock

def next : OpenBlock := ⟨id, fun s h _ _ k => k s (Paid.refl h)⟩

def leave : OpenBlock := ⟨fun _ => Block.ofStmt .skip, fun _ _ _ _ _ => rfl⟩

def seq (b : Block) (rest : OpenBlock) : OpenBlock where
  plug k := b.seq (rest.plug k)
  local_to s h x y agree := by
    change (b.run s).thenContinue _ = (b.run s).thenContinue _
    cases done : b.run s with
    | returned => rfl
    | continuing t =>
      have p := b.paid s h
      rw [done] at p
      exact rest.local_to t p.valid x y (fun u q => agree u (p.trans q))

def branch (c : Reg) (yes no : OpenBlock) : OpenBlock where
  plug k := Block.branch c (yes.plug k) (no.plug k)
  local_to s h x y agree := by
    simp only [Block.branch]
    split
    · exact yes.local_to s h x y agree
    · split
      · exact no.local_to s h x y agree
      · rfl

variable (d : Funding.Grade) (body : OpenBlock) (pause : Block)

/-- The unpaid edge calls the handler before touching the body. -/
def enter (again : Block) : Block where
  run s := if d.units.toNat ≤ credit s then (body.plug again).run (pay s d.units)
           else pause.run s
  paid s h := by
    split
    · rename_i fits
      have p := (charged _ fits h).1
      exact p.trans ((body.plug again).paid _ p.valid)
    · exact pause.paid s h

def iterate : ℕ → Block
  | 0 => pause
  | n + 1 => enter d body pause (iterate n)

theorem later {s t : State} (h : Valid s) (fits : d.units.toNat ≤ credit s)
    (p : Paid (pay s d.units) t) :
    credit t / d.units.toNat + 1 ≤ credit s / d.units.toNat := by
  apply (Nat.le_div_iff_mul_le d.positive_toNat).mpr
  rw [Nat.add_mul,Nat.one_mul]
  have first := (charged _ fits h).2
  have rest := (Nat.div_mul_le_self (credit t) d.units.toNat).trans p.weaken
  omega

theorem stable (n m : ℕ) (s : State) (h : Valid s)
    (hn : credit s / d.units.toNat ≤ n) (hm : credit s / d.units.toNat ≤ m) :
    (iterate d body pause n).run s = (iterate d body pause m).run s := by
  by_cases fits : d.units.toNat ≤ credit s
  · have one := (Nat.le_div_iff_mul_le d.positive_toNat).mpr
      (show 1 * d.units.toNat ≤ credit s by simpa using fits)
    cases n with
    | zero => omega
    | succ k =>
      cases m with
      | zero => omega
      | succ l =>
        simp only [iterate,enter,ite_eq_left fits]
        apply body.local_to _ (charged _ fits h).1.valid
        intro t p
        have := later d h fits p
        exact stable k l t p.valid (by omega) (by omega)
  · cases n <;> cases m <;> simp only [iterate,enter,ite_eq_right fits]
termination_by n

def funded : Block where
  run s := (iterate d body pause (credit s / d.units.toNat)).run s
  paid s h := (iterate _ _ _ _).paid s h

theorem step (s : State) (h : Valid s) :
    (funded d body pause).run s =
      if d.units.toNat ≤ credit s then
        (body.plug (funded d body pause)).run (pay s d.units)
      else pause.run s := by
  let n := credit s / d.units.toNat
  have eq := stable d body pause n (n+1) s h le_rfl (Nat.le_succ _)
  apply eq.trans
  simp only [iterate,enter]
  split
  · rename_i fits
    apply body.local_to _ (charged _ fits h).1.valid
    intro t p
    have := later d h fits p
    exact stable d body pause n _ t p.valid (by unfold n;omega) le_rfl
  · rfl

end OpenBlock
end Mettapedia.Machines.TIsa.FundedLoop
