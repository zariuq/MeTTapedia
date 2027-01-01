module

public import Mettapedia.Machines.TIsa.Hoisting.Positions
public import Mettapedia.Machines.TIsa.AddressWindow

/-!
# Composing unchecked accesses in a counted body

The entry test can discharge bounds, allowance checks, or both.
Each permission is local. Even when bounds are known, reading a
missing byte or an invalid Boolean still fails at the load. A branch
can use a different placement of pointer facts on either side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

open SourceSyntax WordExecution AllowanceHoist


def Enough (omitDebits : Bool) (cost : ℕ) (s : State) : Prop :=
  omitDebits = true → Covered cost s

/-- Assume only the facts which have reached this occurrence. The
body still contains each charge, in its original position. -/
def Replaces (paid : Bool) (pre : State → Prop) (original : Stmt) (fast : Action) : Prop :=
  ∀ s, pre s → Enough paid original.costBound s → fast s = execute s original

variable {paid : Bool} {P Q : State → Prop} {x y : Stmt} {u v : Action}

theorem Enough.weaken {m n : ℕ} {s : State} (h : Enough paid n s) (le : m ≤ n) :
    Enough paid m s := fun on => (Nat.add_le_add_left le _).trans (h on)

theorem Replaces.weaken (h : Replaces paid Q x u) (f : ∀ s, P s → Q s) :
    Replaces paid P x u := fun s pre => h s (f s pre)

theorem Replaces.seq (left : Replaces paid P x u) (right : Replaces paid Q y v)
    (passes : ∀ s t, P s → execute s x = .continuing t → Q t) :
    Replaces paid P (.seq x y) (sequence u v) := by
  intro s pre ok
  rw [Statement.costBound] at ok
  have room := ok.weaken (Nat.le_add_right ..)
  simp only [AllowanceHoist.sequence, execute_seq, left s pre room]
  cases ran : execute s x with
  | returned => rfl
  | continuing t =>
    apply right t (passes s t pre ran)
    intro on
    have bill : Within x.costBound s (execute s x).after := ((licensed x) s (room on)).2
    rw [ran] at bill
    exact bill.remaining (ok on)

def branch (test : Reg) (yes no : Action) : Action := fun s =>
  if s.registers test = 1 then yes s
  else if s.registers test = 0 then no s
  else fail .invalidInput s

theorem Replaces.branch (test : Reg)
    (yes : Replaces paid (fun s => P s ∧ s.registers test = 1) x u)
    (no : Replaces paid (fun s => P s ∧ s.registers test = 0) y v) :
    Replaces paid P (.branch test x y) (Hoisting.branch test u v) := by
  intro s pre ok
  rw [Statement.costBound] at ok
  rw [Hoisting.branch, execute]
  split
  · next h => exact yes s ⟨pre,h⟩ (ok.weaken (le_max_left ..))
  · split
    · next h => exact no s ⟨pre,h⟩ (ok.weaken (le_max_right ..))
    · rfl

theorem Replaces.debit (k : BitVec 32) : Replaces true P (.fund k) (spend k) :=
  fun s _ ok => ((AllowanceHoist.debit k) s (ok rfl)).1

def location (s : State) (ptr : Reg) (d : BitVec 32) :=
  ((s.registers ptr).toNat + d.toInt : Int).toNat

def get (ty : TypeTag) (w : Width) (dst ptr : Reg) (d : BitVec 32) : Action := fun s =>
  match (s.read (location s ptr d) w.bytes).bind (MemoryInstructions.checkedWord ty) with
  | some z => .continuing (s.write dst z)
  | none => fail .invalidInput s

def put (w : Width) (ptr : Reg) (d : BitVec 32) (src : Reg) : Action := fun s =>
  .continuing (s.storeBytes (location s ptr d) (unpackBytes w.bytes (s.registers src)))

/-- The selected address need not be backed or carry a valid Boolean. -/
theorem Replaces.load (ty : TypeTag) (w : Width) (reg : Region) (dst ptr : Reg) (d : BitVec 32)
    (mode : ∀ s, P s → (s.regions reg).mode ≠ .absent)
    (access : ∀ s, P s → (s.regions reg).access? (s.registers ptr) d w.bytes =
      some (location s ptr d)) :
    Replaces paid P (.instruction (.load ty w reg dst ptr d)) (get ty w dst ptr d) := by
  intro s pre _
  simp only [get, execute_instruction, instruction, ite_eq_right (mode s pre),
    access s pre, Option.bind_some]
  cases s.read (location s ptr d) w.bytes with
  | none => rfl
  | some z =>
    simp only [Option.bind_some]
    cases MemoryInstructions.checkedWord ty z <;> rfl

theorem Replaces.store (w : Width) (reg : Region) (ptr : Reg) (d : BitVec 32) (src : Reg)
    (mode : ∀ s, P s → (s.regions reg).mode = .readWrite)
    (access : ∀ s, P s → (s.regions reg).access? (s.registers ptr) d w.bytes =
      some (location s ptr d)) :
    Replaces paid P (.instruction (.store w reg ptr d src)) (put w ptr d src) := by
  intro s pre _
  simp only [put, execute_instruction, instruction, mode s pre, ne_eq, not_true_eq_false,
    ite_false, access s pre]

def offset (s : State) (index : Option Reg) : ℕ :=
  (index.map fun i => (s.registers i).toNat).getD 0

def lea (dst ptr : Reg) (index : Option Reg) (scale : Fin 4) (d : BitVec 32) :
    Action := fun s =>
  .continuing (s.write dst (BitVec.ofInt 64 ((s.registers ptr).toNat +
    (offset s index : Int) * 2^scale.val + d.toInt)))

theorem Replaces.address (reg : Region) (dst ptr : Reg) (index : Option Reg)
    (scale : Fin 4) (d : BitVec 32)
    (mode : ∀ s, P s → (s.regions reg).mode ≠ .absent)
    (access : ∀ s, P s → ∃ a, MemoryInstructions.address?
      ⟨(s.regions reg).base.toNat, (s.regions reg).length.toNat⟩
      (s.registers ptr).toNat (offset s index) scale.val d.toInt = some a) :
    Replaces paid P (.instruction (.address reg dst ptr index scale d))
      (lea dst ptr index scale d) := by
  intro s pre _
  obtain ⟨a,ok⟩ := access s pre
  rw [lea, ← Places.formed ok, BitVec.ofInt_natCast]
  unfold offset at ok
  simp only [execute_instruction, instruction, ite_eq_right (mode s pre), ok]

end Mettapedia.Machines.TIsa.Hoisting
