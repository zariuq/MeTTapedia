module

public import Mettapedia.Machines.TIsa.EquationCompiler.CheckedWords
public import Mettapedia.Machines.TIsa.EquationCompiler.SingleUse

/-!
# An integer loop across different placements

The accumulator reads the old counter. The lexical example first
exchanges two arguments, then uses a local whose value came from a
branch. Scratch contents are arbitrary on each call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Examples

open Checked

def count (ops : Algebra) : Body Word (Fin 2) :=
  .choose (.var 0) (· == 0) (.answer (.var 1))
    (.again [⟨0,.pair (ops .minus) (.var 0) (.num 1)⟩,
             ⟨1,.pair (ops .plus) (.var 1) (.var 0)⟩])

theorem count_valid (ops : Algebra) : (count ops).Valid := by
  simp [count,Body.Valid]

def args (a b : Word) (i : Fin 2) := if i = 0 then a else b

theorem closed (slices : List (Slice 2 Word)) (a b : Word) :
    slices.foldl (more (count machine)) ⟨0,.pause (args a b)⟩ =
      calls (count reference).eval (slices.map Slice.budget).sum (args a b) :=
  signed_runs count (count_valid _) _ _

def registers (k : Nat) : Slice 2 Word := ⟨k,⟨7,5⟩,by decide,fun _ => 41⟩
def mixed (k : Nat) : Slice 2 Word := ⟨k,⟨1,2⟩,by decide,fun _ => 42⟩
def memory (k : Nat) : Slice 2 Word := ⟨k,⟨0,3⟩,by decide,fun _ => 43⟩

theorem across_rooms :
    [registers 1,mixed 0,mixed 1,memory 3].foldl (more (count machine))
      ⟨0,.pause (args 3 0)⟩ = ⟨4,.answer 6⟩ := by
  rw [closed]
  rfl

theorem unbought_exit :
    let r := (memory 3).launch (count machine) (args 3 0)
    r.spent = 3 ∧ (match r.stop with
      | .pause p => p 0 = 0 ∧ p 1 = 6
      | _ => False) := by
  dsimp only
  rw [Slice.correct _ _ (count_valid _)]
  exact ⟨rfl,rfl,rfl⟩

/-- Adding two succeeds. Adding the following one exceeds the signed
range. Recovery must expose the second turn, including its new sum. -/
theorem late_overflow :
    let m : Word := BitVec.intMax 64
    let r := (mixed 5).launch (count machine) (args 2 (m-2))
    r.spent = 2 ∧ (match r.stop with
      | .returnToSource p => p 0 = 1 ∧ p 1 = m
      | _ => False) := by
  dsimp only
  rw [Slice.correct _ _ (count_valid _)]
  exact ⟨rfl,rfl,rfl⟩

def localSwap : Body Nat (Fin 2) :=
  .choose (.var 0) (· == 0)
    (.bind (.choose (.var 1) (· == 4) (.answer (.num 13)) .other) (.answer (.var none)))
    (.again [⟨0,.var 1⟩,⟨1,.var 0⟩])

theorem reusing_place :
    let p : Slice 2 Nat := ⟨2,⟨2,2⟩,by decide,fun _ => 11⟩
    (p.launch localSwap (fun i => if i = 0 then 4 else 0)).stop = .answer 13 ∧
    (p.launch localSwap (fun i => if i = 0 then 3 else 0)).spent = 2 := by
  have ok : localSwap.Valid := by simp [localSwap,Body.Valid]
  dsimp only
  rw [Slice.correct _ _ ok,Slice.correct _ _ ok]
  exact ⟨rfl,rfl⟩

/-- Reserving too little public space would overwrite a parameter as
soon as a local spills. -/
theorem collision :
    let bad : Room := ⟨1,1⟩
    let t : Place → Nat := fun _ => 0
    (bad.load 2 t) (.frame 1) ≠
      (Function.update (bad.load 2 t) (bad.locate 1) 7) (.frame 1) := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.Examples
