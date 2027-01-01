module

public import Mettapedia.Machines.TIsa.EquationCompiler.RegionVisits
public import Mettapedia.Machines.TIsa.EquationCompiler.TurnControls
import Mathlib.Tactic.FinCases

/-!
# An issued two-parameter loop, including its initial memory

The counter and sum occupy registers one and two. The public frame
contains the original arguments in two consecutive little-endian words.
The sum uses the old counter. The compiler allocates the temporaries
from a separate list. There are no assumptions about a previous run,
an existing memory image or the success of the compiler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.CountImage

open RegionWords (Cmd Store)
open SourceSyntax (Reg Region)
open WordExecution (State Capability)
open Image
open Examples (count count_valid)

def frame : Window := ⟨0,2⟩
def room : Room := ⟨2,2⟩
def regs : RegionWords.Places 2 := fun i => if i = 0 then 1 else 2
def temps : List Reg := [3,4,5]

theorem layout : RegionWords.Layout regs temps where
  distinct := by intro i j; fin_cases i <;> fin_cases j <;> decide
  apart := by intro i; fin_cases i <;> decide
  locals := by intro i; fin_cases i <;> decide
  fresh := by decide
  reserved := by decide

def next : Cmd 2 true :=
  .seq (.set 1 (.pair (.binary .add) (.var 1) (.var 0)))
    (.seq (.set 0 (.pair (.binary .sub) (.var 0) (.const 1))) .skip)

def turn : Cmd 2 true :=
  .branch (.pair (.compare .equal) (.var 0) (.const 0))
    (.seq (.put frame.view (.const 0) (.var 1)) (.ret (.const 0))) next

def pause : Cmd 2 false :=
  .seq (.put frame.view (.const 0) (.var 0))
    (.seq (.put frame.view (.const 1) (.var 1)) (.ret (.const 1)))

theorem stores : Save frame 2 (room.opened 2) (List.finRange 2) pause :=
  .next (by decide) (.reg 0) (.next (by decide) (.reg 1) .done)

def moves : Moves (Fin 2) Word :=
  [⟨0,.pair (Checked.machine .minus) (.var 0) (.num 1)⟩,
   ⟨1,.pair (Checked.machine .plus) (.var 1) (.var 0)⟩]

theorem order : schedule (changes moves) =
    .early ⟨1,.pair (Checked.machine .plus) (.var 1) (.var 0)⟩
      (.early ⟨0,.pair (Checked.machine .minus) (.var 0) (.num 1)⟩ .done) := by
  rw [show changes moves = moves from rfl, moves,schedule]
  simp [findReady,Expr.reads,schedule]

theorem issued : Issued frame 2 ((count Checked.machine).compile (room.opened 2)) turn := by
  unfold turn
  refine Issued.choose (Test.compare .equal 0 (.reg 0))
    (Issued.answer (by decide) (.reg 1)) ?_
  change Issued _ _ (.back ((schedule (changes moves)).emit (room.opened 2))) next
  rw [order]
  exact .back (.seq (.reg 1 (.pair (.signed .plus) (.reg 1) (.reg 0)))
    (.seq (.reg 0 (.pair (.signed .minus) (.reg 0) (.num 1))) .skip))

def emitted := (visit turn pause).compile RegionWords.Expr.var regs temps

theorem compiled : ∃ c, emitted = some c :=
  Option.isSome_iff_exists.mp (by decide +kernel)

def base (budget : Word) : RegionWords.Heap :=
  ⟨fun i => if i = 0 then ⟨0,16,.readWrite⟩ else ⟨0,0,.absent⟩,fun _ => none,budget,0⟩

def bytes (budget : Word) (p : Fin 2 → Word) :=
  save frame (save frame (base budget) 0 (p 0)) 1 (p 1)

def memory (budget : Word) (p : Fin 2 → Word) : Store 2 := ⟨p,bytes budget p⟩

def cpu (budget : Word) (p : Fin 2 → Word) : State :=
  let heap := bytes budget p
  ⟨fun i => if i = 1 then p 0 else if i = 2 then p 1 else 0,
    heap.regions,FrameWords.record heap.regions (fun _ => 0),heap.memory,budget,0⟩

def slice (budget : Word) : Slice 2 Word := ⟨budget.toNat,room,by decide,fun _ => 0⟩

theorem physical (budget : Word) (p : Fin 2 → Word) :
    RegionWords.Realizes regs (memory budget p) (cpu budget p) where
  vars := by intro i; fin_cases i <;> rfl
  regions := rfl
  bytes := rfl
  budget := rfl
  receipt := rfl
  coherent := FrameWords.record_coherent _ _ rfl
  valid := Nat.zero_le _
  fits := by
    intro i
    change ((base budget).regions i).base.toNat + ((base budget).regions i).length.toNat < _
    simp only [base]
    split <;> decide

theorem ready (budget : Word) (p : Fin 2 → Word) :
    Represents frame ((slice budget).start p) (memory budget p) := by
  have cap : Fits frame (base budget) := ⟨rfl,by change 16 ≤ 16; decide⟩
  have lo : 0 < frame.size := by decide
  have hi : 1 < frame.size := by decide
  have next : Fits frame (save frame (base budget) 0 (p 0)) := ⟨cap.write,cap.room⟩
  refine ⟨⟨cap.write,cap.room⟩,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i bound
    change (bytes budget p).get _ _ = _
    have choices : i = 0 ∨ i = 1 := by change i < 2 at bound;omega
    rcases choices with rfl|rfl
    · rw [bytes,next.readback hi _ lo,ite_eq_right (by decide),cap.readback lo _ lo,ite_eq_left rfl]
      rfl
    · rw [bytes,next.readback hi _ hi,ite_eq_left rfl]
      rfl

/-- All starts and budgets whose checked trace answers or pauses.
A modular low word is insufficient to recognize an overflowing trace. -/
theorem counted (budget : Word) (p : Fin 2 → Word)
    (ok : Known (calls (count Checked.reference).eval budget.toNat p).stop) :
    let r := calls (count Checked.reference).eval budget.toNat p
    ∃ c t, emitted = some c ∧
      RegionWords.Code.run c (cpu budget p) = .returned .completed (code r.stop) t ∧
      payload frame (RegionWords.snapshot regs t) r.stop ∧ t.spent.toNat = r.spent := by
  have ops : Checked.reference = Checked.machine :=
    funext fun op => funext fun a => funext fun b => (Checked.on_words op a b).symm
  rw [ops] at ok ⊢
  obtain ⟨c,made⟩ := compiled
  have credit : (memory budget p).heap.credit = (slice budget).budget := Nat.sub_zero _
  obtain ⟨t,run,result,spent⟩ :=
    Image.machine (count_valid _) (r := room) rfl issued stores (by decide) (ready budget p)
      credit layout (physical budget p) made ok
  rw [show (cpu budget p).spent.toNat = 0 from rfl, Nat.zero_add] at spent
  exact ⟨c,t,made,run,result,spent⟩

end Mettapedia.Machines.TIsa.EquationCompiler.CountImage
