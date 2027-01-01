module

public import Mettapedia.Machines.RegisterCode.TailRegionLoop

/-!
# Bounding the addresses and arguments of a register loop

A short instruction path need not fit a small frame. Check each local
and temporary address, the read and write sites of every pattern, and
the number of simultaneously staged actuals. These are counts of values.
Their payload sizes and matcher workspace are separate resources.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion

variable {V L O P H : Type}

structure Space where
  registers : Nat
  arguments : Nat

namespace Space

variable (b : Space)

def covers (slots : Finset Nat) := ∀ i ∈ slots, i < b.registers

def args (xs : List (Operand L)) :=
  xs.length ≤ b.arguments ∧ b.covers (operandRegs xs)

variable (π : Patterns P)
mutual
def fitsOne : Instr L O P H → Prop
  | .move dst a => dst < b.registers ∧ b.covers a.regs
  | .op dst _ xs => dst < b.registers ∧ b.args xs
  | .opRet _ xs | .tailCall _ xs => b.args xs
  | .ite a t e => b.covers a.regs ∧ fits t ∧ fits e
  | .iteOp _ xs t e => b.args xs ∧ fits t ∧ fits e
  | .bind a p => b.covers a.regs ∧ b.covers (π.patReads p).toFinset ∧
      b.covers (π.patSlots p).toFinset
  | .ret a => b.covers a.regs
  | .call .. => False

def fits : Body L O P H → Prop
  | [] => True
  | i :: rest => fitsOne i ∧ fits rest
end

def inside (r : Regs V) := ∀ i, b.registers ≤ i → r i = none

/-- A representation with exactly the proposed register capacity. -/
def store (r : Regs V) : Fin b.registers → Option V := fun i => r i.val
def load (r : Fin b.registers → Option V) : Regs V :=
  fun i => if h : i < b.registers then r ⟨i,h⟩ else none

theorem packed {r : Regs V} (ok : b.inside r) : b.load (b.store r) = r := by
  funext i
  unfold load
  split
  · rfl
  · exact (ok i (by omega)).symm

def safe : Option (Exit V H) → Prop
  | none | some (.ordinary (.ret _)) => True
  | some (.ordinary (.next r)) => b.inside r
  | some (.transfer _ xs r) => b.inside r ∧ xs.length ≤ b.arguments

def held : State V H → Prop
  | .finish _ => True
  | .request _ xs r => b.inside r ∧ xs.length ≤ b.arguments

variable {b} {S : Sem V L O P H}

theorem put {r : Regs V} (inside : b.inside r) {i : Nat} (ok : i < b.registers) (x : V) :
    b.inside (Function.update r i (some x)) := by
  intro j hj
  rw [Function.update_of_ne (by omega : j ≠ i)]
  exact inside j hj

private theorem readLength {r : Regs V} {xs : List (Operand L)} {vs : List V}
    (read : readAll S r xs = some vs) : vs.length = xs.length := by
  induction xs generalizing vs with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [readAll] at read
    obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact congrArg Nat.succ (ih got)

private theorem follows {run : Run V H} {f : Regs V → Run V H}
    (one : b.safe run.1) (more : ∀ r, b.inside r → b.safe (f r).1) :
    b.safe (follow run f).1 := by
  obtain ⟨_|o,n⟩ := run
  · trivial
  cases o with
  | transfer => exact one
  | ordinary o =>
    cases o with
    | next r => exact more r one
    | ret => trivial

private theorem forks {test : Option Bool} {yes no : Regs V → Run V H} {r : Regs V}
    (y : b.safe (yes r).1) (n : b.safe (no r).1) :
    b.safe (branch test yes no r).1 := by
  cases test with
  | none => trivial
  | some t => cases t; exact n; exact y

mutual
theorem issue_safe : ∀ (i : Instr L O P H), b.fitsOne S.toPatterns i →
    ∀ r, b.inside r → b.safe (issue S i r).1
  | .move dst a, ok, r, bounded => by
    rw [fitsOne] at ok
    simp only [issue,step]
    cases read S r a with
    | none => trivial
    | some v => exact put bounded ok.1 v
  | .op dst o xs, ok, r, bounded => by
    rw [fitsOne] at ok
    simp only [issue,step]
    cases readAll S r xs with
    | none => trivial
    | some vs =>
      rw [Option.bind_some]
      cases S.op o vs with
      | none => trivial
      | some v => exact put bounded ok.1 v
  | .opRet o xs, _, r, _ => by
    simp only [issue,step]
    cases readAll S r xs with
    | none => trivial
    | some vs => rw [Option.bind_some]; cases S.op o vs <;> trivial
  | .ret a, _, r, _ => by
    simp only [issue,step]
    cases read S r a <;> trivial
  | .call .., bad, _, _ => by rw [fitsOne] at bad; exact bad.elim
  | .tailCall h xs, ok, r, bounded => by
    rw [fitsOne] at ok
    rw [issue]
    cases got : readAll S r xs with
    | none => trivial
    | some vs => exact ⟨bounded,(readLength got).le.trans ok.1⟩
  | .bind a p, ok, r, bounded => by
    rw [fitsOne] at ok
    simp only [issue,step]
    cases read S r a with
    | none => trivial
    | some v =>
      rw [Option.bind_some]
      cases got : S.bindLet p v r with
      | none => trivial
      | some t =>
        change b.inside t
        intro j hj
        have out : j ∉ S.patSlots p :=
          fun hin => (Nat.not_lt.mpr hj) (ok.2.2 _ (List.mem_toFinset.mpr hin))
        rw [S.bindLet_frame got j out]
        exact bounded j hj
  | .ite _ y n, ok, r, bounded | .iteOp _ _ y n, ok, r, bounded => by
    rw [fitsOne] at ok
    rw [issue]
    exact forks (walk_safe y ok.2.1 r bounded) (walk_safe n ok.2.2 r bounded)

theorem walk_safe : ∀ (code : Body L O P H), b.fits S.toPatterns code →
    ∀ r, b.inside r → b.safe (walk S code r).1
  | [], _, _, bounded => bounded
  | i::rest, ok, r, bounded => by
    rw [fits] at ok
    rw [walk]
    exact follows (issue_safe i ok.1 r bounded) (walk_safe rest ok.2)
end

variable (S : Sem V L O P H) (plan : Layout S)

def FitsEntry (b : Space) := ∀ h vs e, S.enter h vs = some e →
  e.locals ≤ b.registers ∧ (∀ i ∈ e.bound, (e.regs i).isSome) ∧ b.fits S.toPatterns (plan.emit e)

theorem maintained (scopeOK : EntersScoped S) (ok : FitsEntry S plan b)
    (n : Nat) (s : State V H) (startOK : b.held s) :
    b.held (slice S plan n s).1 := by
  induction n generalizing s with
  | zero => exact startOK
  | succ n ih =>
    cases s with
    | finish v => rw [stopped]; trivial
    | request h vs frame =>
      rw [start]
      apply ih
      rw [enter]
      cases found : S.enter h vs with
      | none => trivial
      | some e =>
        obtain ⟨bound,_,good⟩ := ok h vs e found
        have inside : b.inside (e.fill frame) := by
          intro i hi
          have out : i ∉ e.bound := by
            intro live
            have := (scopeOK h vs e found).1 i live
            omega
          simp [Entered.fill,out,startOK.1 i hi]
        have safe := walk_safe _ good _ inside
        generalize (walk S (plan.emit e) (e.fill frame)).1 = x at safe ⊢
        cases x with
        | none => trivial
        | some x =>
          cases x with
          | transfer => exact safe
          | ordinary o => cases o <;> trivial

end Space
end Mettapedia.Machines.RegisterCode.TailRegion
