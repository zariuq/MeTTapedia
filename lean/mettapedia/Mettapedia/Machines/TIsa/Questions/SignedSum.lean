module

public import Mettapedia.Machines.TIsa.Questions.Handoff
public import Mettapedia.Machines.TIsa.SignedOverflow

/-!
# An exact sum across a chain of lookups

The next request is made after adding the previous reply. The
first implementation has a word-sized signed accumulator and one
pending addend. Entry or arithmetic may decline. The second keeps
two unbounded natural numbers and subtracts once at the end.
An absent row finishes the entire sum without an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


open SourceSyntax WordExecution FundedLoop

namespace Sum

inductive Input where
  | more (count : ℕ) (prior delta : Int)
  | missing

abbrev Action := Turn Input ℕ (Option Int) (Option Int)

def after : ℕ → Int → Action
  | 0, total => .answer (some total)
  | k+1, total => .ask k (fun v =>
      match v with
      | none => .missing
      | some x => .more k total x)

def task : Input → Action
  | .more n a b => after n (a+b)
  | .missing => .answer none

def initial (n : ℕ) (a b : Int) (lost : Bool) : State where
  registers r :=
    if r = 1 then BitVec.ofInt 64 a else if r = 2 then BitVec.ofInt 64 b
    else if r = 3 then BitVec.ofNat 64 n else if r = 4 then booleanWord lost else 0
  regions _ := ⟨0,0,.absent⟩
  frame _ := 0
  memory _ := none
  budget := 0
  spent := 0

def pack : Input → Option State
  | .missing => some (initial 0 0 0 true)
  | .more n a b =>
    if (BitVec.ofNat 64 n).toNat = n ∧
       (BitVec.ofInt 64 a).toInt = a ∧ (BitVec.ofInt 64 b).toInt = b
    then some (initial n a b false)
    else none

abbrev Packet := Word × Word × Word

def readPacket (s : State) : Packet := (s.registers 3,s.registers 1,s.registers 4)

def addition : Stmt := .instruction (.checked .sadd 1 1 2)

def signed : Interface Input Empty Packet ℕ (Option Int) (Option Int) where
  ops := Empty.elim
  code := addition.toStore
  input := pack
  next := readPacket
  ret := readPacket
  receive := fun
    | .returned .. => none
    | .continuing (n,x,lost) =>
      if lost = 1 then some (.answer none)
      else some (after n.toNat x.toInt)

theorem signed_law : signed.Partial task := by
  intro s t h
  have word (w : State) :
      (Extended.meaning (E := Empty) Empty.elim addition.toStore).close.run w =
        if (w.registers 1).saddOverflow (w.registers 2) then fail .overflow w
        else .continuing (w.write 1 (w.registers 1 + w.registers 2)) := by
    rw [Extended.conserves, addition, execute_instruction, instruction]
    simp only [Checked.overflows, Checked.evaluate]
    by_cases wrapped : (w.registers 1).saddOverflow (w.registers 2) = true <;> simp [wrapped,fail]
  cases s with
  | missing =>
    simp only [signed, Interface.turn, pack, Option.bind_eq_bind, Option.bind_some, word] at h
    exact (Option.some.inj (show some (.answer none : Action) = some t from h)).symm
  | more n a b =>
    simp only [signed, Interface.turn, pack, Option.bind_eq_bind] at h
    split at h
    · rename_i fits
      obtain ⟨count,left,right⟩ := fits
      simp only [Option.bind_some, word] at h
      by_cases wrapped : (BitVec.ofInt 64 a).saddOverflow (BitVec.ofInt 64 b) = true
      · have bad : ((initial n a b false).registers 1).saddOverflow ((initial n a b false).registers 2) = true := wrapped
        rw [ite_eq_left bad] at h
        cases h
      · have ok := wrapped
        have exactAdd : (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a+b := by
          have eq := not_not.mp (mt (SignedOverflow.saddOverflow_iff_wraps (w := 63)
            (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).mpr ok)
          exact eq.trans (congrArg₂ (· + ·) left right)
        simp [Places.observe, readPacket, State.write, initial, booleanWord, exactAdd, count, wrapped] at h
        exact h.symm
    · cases h

/-- Twelve separate physical slots, with the remaining four unused. -/
def slots : Reg ↪ Fin 16 :=
  ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val 16) h)⟩

abbrev Cpu := Places.Frame (Fin 16) Bool

def install (s : State) : Cpu where
  cpu := ⟨fun i => if h : i.val < 12 then s.registers ⟨i.val,h⟩ else 0, fun _ => false, s.memory⟩
  regions := s.regions
  frame := s.frame
  budget := s.budget
  spent := s.spent

theorem installed (s : State) : Places.Fits (Places.Homes.bank slots) s (install s) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  intro i _
  change some (if h : i.val < 12 then s.registers ⟨i.val,h⟩ else 0) = some (s.registers i)
  rw [dite_eq_left i.isLt]

def physical : Placement signed (Fin 16) Bool where
  entry := Places.Homes.bank slots
  normal := Places.Homes.bank slots
  returned := Places.Homes.bank slots
  code := Places.Homes.program slots addition.toStore
  assembly := Places.Homes.implements slots addition.toStore
  readNext := fun _ _ h => congrArg readPacket h.all
  readRet := fun _ _ h => congrArg readPacket h.all
  pack := fun s => some (install s)
  installs := by rintro s _ h; cases h; exact installed s
  poll := fun _ => false

def narrow (w : ℕ → Option Int) : Image task w Cpu :=
  physical.image signed_law (service := some ∘ w) (fun _ _ h => (Option.some.inj h).symm)

end Sum

end Mettapedia.Machines.TIsa.Questions
