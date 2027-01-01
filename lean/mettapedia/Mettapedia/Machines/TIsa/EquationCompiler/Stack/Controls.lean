module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.LateUse
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Names
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Window

/-!
# Returns through two distinct call sites

The two recursive calls have the same arguments. Their destinations
and the scopes waiting for their results are different. The second
return uses the saved result of the first call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

namespace Controls

def branch : FunctionBody 1 :=
  .choose (.var 0) (· == 0) (.answer (.num 1))
    (.wait (.again fun _ => .pair (Checked.machine .minus) (.var 0) (.num 1))
      (.wait (.again fun _ => .pair (Checked.machine .minus) (.var 0) (.num 1))
        (.answer (.pair (Checked.machine .plus) (.var 1) (.var 2)))))

def names := catalog [[true],[true,true],[true]]
def route := Route.named names

theorem dispatch_ok : Admitted route branch := by
  apply (named_iff (names := names) (by decide)).mpr
  intro p found
  simp [branch,sites] at found
  rcases found with h|h <;> have h' := congrArg List.reverse h <;>
    simp at h' <;> subst p <;> decide

theorem missing : ¬Admitted (.named [[true]]) branch := by
  intro ok
  have bad := (named_iff (names := [[true]]) (by decide)).mp ok [true,true] (by decide)
  exact (by decide : [true,true] ∉ ([[true]] : List Path)) bad

def args (w : Word) : Env 1 := fun _ => w
def stack : Memory := fun _ => 99

def result : Event 1 → Option Word
  | .answer v => some v
  | _ => none

def isFull : Event 1 → Bool
  | .full => true
  | _ => false

def isPaused : Event 1 → Bool
  | .next _ => true
  | _ => false

theorem two_returns :
    result (attempt route branch 6 [1,0,2,1,1] (args 1) stack) = some 2 ∧
    isPaused (attempt route branch 6 [4] (args 1) stack) ∧
    isFull (attempt route branch 2 [5] (args 1) stack) := by decide +kernel

theorem nested :
    result (restart route branch [0,2,5,6] (args 2) stack (fun _ => stack) 2 1) = some 4 ∧
    isFull (restart route branch [13] (args 2) stack (fun _ => stack) 1 1) := by decide +kernel

theorem completed :
    ∃ n, n < 13 ∧ Returns branch branch (args 2) n 4 := by
  apply (answer_exact (grants := [0,2,5,6]) (argsIn := args 2)
    (limit := 6) (scratch := stack) dispatch_ok ?_).mp
  · have eq : result (attempt route branch 6 [0,2,5,6] (args 2) stack) = some 4 := by
      decide +kernel
    generalize attempt route branch 6 [0,2,5,6] (args 2) stack = e at eq ⊢
    cases e <;> simp_all [result]
  · have small : isFull (attempt route branch 6 [0,2,5,6] (args 2) stack) = false := by
      decide +kernel
    intro eq
    rw [eq] at small
    contradiction

/-- A handoff after descending two levels. Returning the live argument
would give the base-case zero in place of the original two. -/
def decline : FunctionBody 1 :=
  .choose (.var 0) (· == 0) .other
    (.wait (.again fun _ => .pair (Checked.machine .minus) (.var 0) (.num 1))
      (.answer (.var 1)))

def lastParam : Event 1 → Option Word
  | .next z => some (z.params 0)
  | _ => none

def handed : Report 1 → Option Word
  | .turn v => some (v 0)
  | _ => none

theorem original :
    lastParam (attempt .table decline 4 [1,1] (args 2) stack) = some 0 ∧
    handed (report (copy (args 2) stack) (attempt .table decline 4 [1,1,1] (args 2) stack)) =
      some 2 := by decide +kernel

end Controls

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
