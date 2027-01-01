module

public import Mettapedia.Machines.TIsa.RegionWords.Entry

/-!
# One compiled body with four different exits

A paid turn writes byte 88, then either leaves or reads a word-sized
index into the same one-byte region. A failed read observes the write
and the debit already made. A refused entry observes neither.

One placement and one program work for all four observations. Each
program input has its own explicit legal memory and charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop


namespace Pressure.Controls

def cell : View := ⟨0,.byte⟩
def price : Funding.Grade := ⟨1,by decide⟩
def args : Subst 2 2 := Expr.var

def code : Cmd 2 false :=
  .paid price
    (.seq (.put cell (.const 0) (.const 88))
      (.branch (.var 1) (.ret (.get cell (.var 0))) .leave))
    (.ret (.const 7))

def input (budget index flag : Word) : Store 2 :=
  ⟨fun i => if i = 0 then index else flag,
   ⟨fun r => if r = 0 then ⟨64,1,.readWrite⟩ else ⟨0,0,.absent⟩,
    fun a => if a = 64 then some 0 else none, budget, 0⟩⟩

def written (index flag : Word) : Store 2 :=
  let store := (input 1 index flag).pay price
  {store with heap := {store.heap with
    memory := writeBytes store.heap.memory 64 (unpackBytes 1 88)}}

theorem legal (b i f : Word) : Legal (input b i f) := by
  refine ⟨?_,?_⟩
  · exact Nat.zero_le _
  · intro r
    by_cases h : r = 0 <;> simp [input,h]

theorem paused :
    Run args.meaning code (input 0 0 1) (input 0 0 1) (.ret .completed 7) :=
  .pauseReturn _ (by decide) (.ret rfl)

theorem left :
    Run args.meaning code (input 1 0 0) (written 0 0) .next := by
  apply Run.paidLeave _ (by decide)
  apply Run.seq (t := written 0 0)
  · exact Run.put (h := (written 0 0).heap) rfl
  · apply Run.branch (v := 0) rfl
    exact .leave _ _

theorem read :
    Run args.meaning code (input 1 0 1) (written 0 1) (.ret .completed 88) := by
  apply Run.paidReturn _ (by decide)
  apply Run.seq (t := written 0 1)
  · exact Run.put (h := (written 0 1).heap) rfl
  · apply Run.branch (v := 1) rfl
    exact .ret rfl

theorem failed :
    Run args.meaning code (input 1 1 1) (written 1 1) invalid := by
  apply Run.paidReturn _ (by decide)
  apply Run.seq (t := written 1 1)
  · exact Run.put (h := (written 1 1).heap) rfl
  · apply Run.branch (v := 1) rfl
    exact .retFault rfl

theorem visible :
    (written 1 1).heap.spent = 1 ∧ (written 1 1).heap.memory 64 = some 88 ∧
    (input 0 0 1).heap.spent = 0 ∧ (input 0 0 1).heap.memory 64 = some 0 := by decide

def produces {P F : Type} [DecidableEq P] (p : Reg ↪ P) (flags : F → Bool)
    (ρ : Places 2) (program : Code) (origin out : Store 2) (sig : Signal false) : Prop :=
  ∃ (s : State) (target : TIsa.Places.Frame P F),
    Realizes ρ origin s ∧ TIsa.Places.Fits (TIsa.Places.Homes.bank p) s target ∧
    target.cpu.flag = flags ∧
    (TIsa.Places.Homes.program p program TIsa.Places.pass target).map
      (TIsa.Places.readExit (TIsa.Places.Homes.bank p) (TIsa.Places.Homes.bank p)
        (snapshot ρ) (snapshot ρ)) = some (TIsa.Places.finish out sig)

theorem four {P F : Type} [DecidableEq P] (p : Reg ↪ P) (flags : F → Bool) :
    ∃ (ρ : Places 2) (regs : List Reg) (program : Code), Layout ρ regs ∧ code.compile args ρ regs = some program ∧
      produces p flags ρ program (input 0 0 1) (input 0 0 1) (.ret .completed 7) ∧
      produces p flags ρ program (input 1 0 0) (written 0 0) .next ∧
      produces p flags ρ program (input 1 0 1) (written 0 1) (.ret .completed 88) ∧
      produces p flags ρ program (input 1 1 1) (written 1 1) invalid := by
  obtain ⟨ρ,regs,program,l,make,all⟩ :=
    (admits_iff p flags code args).mp ⟨rfl,by decide⟩
  have reached {b i f : Word} {y sig} (ran : Run args.meaning code (input b i f) y sig) :
      produces p flags ρ program (input b i f) y sig := by
    obtain ⟨s,state,init,fit,h,_,both⟩ := all _ (legal b i f)
    exact ⟨s,state,init,fit,h,(both y sig).mp ran⟩
  exact ⟨ρ,regs,program,l,make,reached paused,reached left,reached read,reached failed⟩

theorem tight :
    need args code = 2 ∧
    (∀ ρ : Places 2, code.compile args ρ [3] = none) ∧
    (∀ ρ : Places 2, (code.compile args ρ [3,4]).isSome = true) := by
  refine ⟨rfl,fun _ => ?_,fun ρ => (command code args ρ [3,4]).mpr ⟨rfl,by decide⟩⟩
  rfl

theorem invalid_place :
    let cmd : Cmd 1 false := .set 0 (.const 9)
    ∀ (ρ : Places 2) (free : List Reg), cmd.compile (fun _ => .const 5) ρ free = none := by
  intro cmd ρ free
  cases free <;> rfl

end Pressure.Controls

end Mettapedia.Machines.TIsa.RegionWords

