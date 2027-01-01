module

public import Mettapedia.Machines.TIsa.FrameForecast

/-!
# An exact limit on static loop counts

The two arms have one and two frame loads. They use different
region bases. A stable condition takes the first arm on every turn.
The least charge for retaining one word is one initial load.

The ratio below concerns loads of the two base words alone. It does
not measure the cost of the remainder of the loop or its runtime.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters.Examples

open SourceSyntax WordExecution MemoryCost ResourceSelection

def wordAt (k : Slot) (r : Reg) : Stmt := .instruction (.loadFrame .pointer r k)
def body : Stmt := .branch 2 (wordAt 0 4) (.seq (wordAt 2 4) (wordAt 2 5))
def loopOf (cap : BitVec 32) : Stmt := .counted 3 1 cap body

theorem syntactic (cap : BitVec 32) :
    estimate (loopOf cap) 0 = 1 ∧ estimate (loopOf cap) 2 = 2 := by
  constructor <;> rfl

theorem selected (cap : BitVec 32) :
    choose (estimate (loopOf cap)) (fun _ : ℕ => 1) [2,0] [0] =
      (⟨{2}, {0}⟩ : Plan Slot ℕ) := by rfl

private theorem turn (s : State) (yes : s.registers 2 = 1) (k : ℕ) (keys : Finset Slot) :
    counted (accesses keys) (s, k) body =
      .continuing (s.write 4 (s.frameWord 0), k + (if 0 ∈ keys then 1 else 0)) := by
  change Structured.execute countedView _ _ (.branch 2 _ _) = _
  rw [Structured.execute]
  have yes' : countedView.read (s, k) 2 = 1 := yes
  rw [ite_eq_left yes']
  rfl

private theorem turns (n : ℕ) (s : State) (yes : s.registers 2 = 1)
    (k : ℕ) (keys : Finset Slot) :
    (Structured.loop countedView (fun z => counted (accesses keys) z body) 3 none n (s, k)).after.2 =
      k + n * (if 0 ∈ keys then 1 else 0) := by
  induction n generalizing s k with
  | zero => simp [Structured.loop, Structured.Flow.after]
  | succ n ih =>
    rw [Structured.loop]
    simp only [Structured.continueLoop, turn s yes, Structured.Flow.thenContinue]
    rw [Nat.succ_mul, Nat.add_comm (n * _), ← Nat.add_assoc]
    exact ih ((s.write 4 (s.frameWord 0)).write 3 (s.registers 3 + 1))
      (by simp [State.write, yes]) _

theorem observed (s : State) (cap : BitVec 32) (ok : (s.registers 1).toNat ≤ cap.toNat)
    (yes : s.registers 2 = 1) (keys : Finset Slot) :
    demand keys s (loopOf cap) =
      (s.registers 1).toNat * (if 0 ∈ keys then 1 else 0) := by
  unfold demand counted loopOf
  rw [Structured.execute]
  have pass : ¬ cap.toNat < (countedView.read (s, 0) 1).toNat := Nat.not_lt.mpr ok
  rw [ite_eq_right pass]
  exact (turns _ (s.write 3 0) (by simp [State.write, yes]) 0 keys).trans (Nat.zero_add _)

/-- The input determines the gap. A million iterations on this path
cost a million extra frame reads under the static ranking. -/
theorem loss (s : State) (cap : BitVec 32) (ok : (s.registers 1).toNat ≤ cap.toNat)
    (yes : s.registers 2 = 1) :
    let program := loopOf cap
    let chooseCold := choose (estimate program) (fun _ : ℕ => 1) [2,0] [0]
    let chooseHot : Plan Slot ℕ := ⟨{0}, {0}⟩
    cost {0,2} s program (fun _ => 1) chooseCold = (s.registers 1).toNat + 1 ∧
    cost {0,2} s program (fun _ => 1) chooseHot = 1 := by
  simp [cost, selected, observed s cap ok yes]

/-- Retaining two aliases in one location is sound precisely at
entries where they still agree. -/
def shared : Layout ℕ :=
  ⟨fun i => if i = 0 ∨ i = 2 then some 0 else none, by decide⟩

theorem aliases (s : State) :
    (∃ file, Holds shared s file) ↔ s.frame 0 = s.frame 2 := by
  rw [possible]
  constructor
  · intro h
    exact h 0 2 0 rfl rfl
  · intro same i j r left right
    simp [shared] at left right
    rcases left.1 with rfl | rfl <;> rcases right.1 with rfl | rfl <;>
      simp [State.frameWord, same]

end Mettapedia.Machines.TIsa.FrameRegisters.Examples
