module

public import Mettapedia.Machines.TIsa.Hoisting.Versioning

/-!
# A full sweep from the entry words

A loop scans words from a pointer, forms an address on every turn,
then charges one of two prices. A Boolean read can control early exit.
A successful entry test dispenses with both address checks, the
individual access checks and the borrow branches. The guarded version
keeps every original receipt and each failure at the load.

Input registers 1 and 3 hold the bound and the starting pointer.
Register 2 is the loop index. The address and the read word occupy
4 and 5. Register 6 selects the price.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

open SourceSyntax WordExecution AllowanceHoist


namespace Sweep

variable {reg : Region} {s : State} {n i : ℕ}

def offsetIn (reg : Region) (s : State) := s.registers 3 - (s.regions reg).base

def cost : Stmt := .branch 6 (.fund 3) (.fund 4)

def body (reg : Region) (ty : TypeTag) : Stmt :=
  .seq (.instruction (.address reg 4 3 (some 2) 3 0))
    (.seq (.instruction (.load ty .word64 reg 5 4 0)) cost)

def fast (ty : TypeTag) : Action :=
  sequence (lea 4 3 (some 2) 3 0)
    (sequence (get ty .word64 5 4 0) (branch 6 (spend 3) (spend 4)))

def request := Span.access 0 0 8

def check (reg : Region) (s : State) : Bool :=
  request.test (offsetIn reg s) (s.regions reg).length 8 ((s.registers 1).setWidth 32) &&
    paid (s.registers 1) 4 s

structure Entry (reg : Region) (s : State) : Prop where
  mode : (s.regions reg).mode ≠ .absent
  within : (s.regions reg).base.toNat + (s.regions reg).length.toNat < 2 ^ 64
  lower : (s.regions reg).base.toNat ≤ (s.registers 3).toNat
  upper : (s.registers 3).toNat ≤ (s.regions reg).base.toNat + (s.regions reg).length.toNat
  receipt : s.spent.toNat ≤ s.budget.toNat

def dest (reg : Region) (s : State) :=
  (Position.seed (offsetIn reg s).toNat).next true 3 0

def Start (s : State) (i : ℕ) (t : State) :=
  t.regions = s.regions ∧ t.registers 3 = s.registers 3 ∧ (t.registers 2).toNat = i

def Middle (reg : Region) (s : State) (i : ℕ) (t : State) :=
  t.regions = s.regions ∧ (dest reg s).Represents (s.regions reg) i (t.registers 4)

theorem issued {t} (entry : Entry reg s) (head : Start s i t)
    (room : request.Ends (offsetIn reg s).toNat 8 n (s.regions reg).length.toNat) (turn : i < n) :
    ∃ a, MemoryInstructions.address?
      ⟨(t.regions reg).base.toNat, (t.regions reg).length.toNat⟩
      (t.registers 3).toNat (offset t (some 2)) (3 : Fin 4).val (0 : BitVec 32).toInt = some a ∧
      (dest reg s).Represents (s.regions reg) i (BitVec.ofNat 64 a) := by
  have enough := ((Span.joined _ _ _ _ _ _).mp room).1
  have eq : offset t (some 2) = i := head.2.2
  rw [eq,head.1,head.2.1]
  exact Position.form true 3 0 entry.within (Position.initial i entry.lower entry.upper)
    turn enough

theorem step (ty : TypeTag) (entry : Entry reg s)
    (room : request.Ends (offsetIn reg s).toNat 8 n (s.regions reg).length.toNat) (turn : i < n) :
    Replaces true (Start s i) (body reg ty) (fast ty) := by
  apply Replaces.seq (Q := Middle reg s i)
  · apply Replaces.address
    · intro t h
      rw [h.1]
      exact entry.mode
    · intro t h
      obtain ⟨a,ok,_⟩ := issued entry h room turn
      exact ⟨a,ok⟩
  · apply Replaces.seq (Q := fun t => t.regions = s.regions)
    · apply Replaces.load
      · intro t h
        rw [h.1]
        exact entry.mode
      · intro t h
        rw [h.1]
        exact Position.access 0 .word64 entry.within h.2 turn room
    · exact Replaces.branch 6 (Replaces.debit _) (Replaces.debit _)
    · intro t u start ran
      have stable := AddressWindow.execute_regions t
        (.instruction (.load ty .word64 reg 5 4 0))
      rw [ran] at stable
      exact stable.trans start.1
  · intro t u start ran
    obtain ⟨a,ok,fact⟩ := issued entry start room turn
    have access : (t.regions reg).mode ≠ .absent := by rw [start.1]; exact entry.mode
    unfold offset at ok
    simp only [execute_instruction, instruction, ite_eq_right access] at ran
    rw [ok] at ran
    cases ran
    exact ⟨start.1, by simpa [State.write] using fact⟩

private def policy : WritePolicy.Policy := ⟨fun r => r == 4 || r == 5,fun _ _ _ => false⟩

theorem next (ty : TypeTag) {t u} (head : Start s i t) (small : i+1 < 2^64)
    (ran : execute t (body reg ty) = .continuing u) : Start s (i+1) (bump u 2) := by
  have keep := WordEffects.preserves_register policy (body reg ty) t (by rfl)
  have idx := keep 2 (by decide)
  have ptr := keep 3 (by decide)
  have caps := AddressWindow.execute_regions t (body reg ty)
  rw [ran] at idx ptr caps
  refine ⟨caps.trans head.1, ?_, ?_⟩
  · simpa [bump,State.write,Structured.Flow.after] using ptr.trans head.2.1
  · have eq : (u.registers 2).toNat = i := (congrArg BitVec.toNat idx).trans head.2.2
    simp only [bump, State.write, Function.update_self, BitVec.toNat_add, eq]
    exact Nat.mod_eq_of_lt small

/-- Counted and early-exit variants, including zero and excessive
counts. The check is evaluated on the original arguments. -/
theorem runs (reg : Region) (ty : TypeTag) (cap : BitVec 32) (g : Option Reg)
    (s : State) (entry : Entry reg s) :
    selectLoop (check reg) (body reg ty) (fast ty) 2 1 cap g s =
      start (fun t => execute t (body reg ty)) 2 1 cap g s := by
  apply selected _ _ _ _ _ true
  intro n _ fits success
  have bounded : (s.registers 1).toNat < 2 ^ 32 := lt_of_le_of_lt fits cap.isLt
  have enough := Bool.and_eq_true _ _ |>.mp success
  have range := ((Span.test_iff request _ _ _ _ (by decide) (by decide)).mp enough.1).1
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bounded] at range
  refine ⟨Start s, ?_, (fun i hi => step ty entry range hi), ?_, ?_⟩
  · simp [Start,State.write]
  · intro i hi t u head ran
    exact next ty head (by unfold n at hi; omega) ran
  · exact priced entry.receipt fits (by decide : 4 < 2^32) (le_refl 4) enough.2

end Sweep

end Mettapedia.Machines.TIsa.Hoisting
