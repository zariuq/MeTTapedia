module

public import Mettapedia.Machines.ForeignCall.Replay

/-!
# Moving a cut across an edit

A flag at location 0 chooses which price to read. A change to the
unselected price leaves an earlier query repeatable. A change to the
selected price can turn a silent replay into the wrong answer. The
last example has no host effects at all and still cannot be restarted.
-/

@[expose] public section

namespace Mettapedia.Machines.ForeignCall.Questions.Controls

open Session

abbrev Signal := Effect ℕ ℕ Bool
abbrev Scripted := FastState ℕ ℕ Bool ℕ Bool

def prices (selected other : ℕ) : Store ℕ ℕ
  | 0 => 1
  | 1 => selected
  | _ => other

def choose : Library ℕ ℕ Bool ℕ Bool
  | true => .observe 0 fun k => .observe k fun v => .done (.page [v] none)
  | false => .action (.write 2 0) (.done (.page [] none))

def start : Scripted :=
  enter ⟨prices 7 11,[.request true .empty],[]⟩

def stepper := machine (host choose)

theorem read_path : footprint choose 1 start = {0,1} := by decide

theorem unselected (other : ℕ) (fuel : ℕ) :
    let cut := inWorld (run stepper 1 start) (prices 7 other)
    resume (run stepper (1+fuel) (restart start cut)) =
      run (Term.reduce (host choose)) fuel (resume cut) := by
  apply checked_restart
  · rfl
  · rw [read_path]
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> rfl

theorem selected :
    let cut := run stepper 1 start
    let now := inWorld cut (prices 8 11)
    cut.history = [] ∧
    (run stepper 1 now).history = [.answer 7] ∧
    (run stepper 2 (restart start now)).history = [.answer 8] := by decide

theorem delivered :
    let cut := run stepper 2 start
    cut.events = [] ∧ cut.history = [.answer 7] ∧
    (run stepper 2 (restart start cut)).history = [.answer 7,.answer 7] := by decide

end Mettapedia.Machines.ForeignCall.Questions.Controls
