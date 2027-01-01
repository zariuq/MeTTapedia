module

public import Mettapedia.GSLT.Compilation.BottomUp.CompilerSpace

/-!
# An inactive import meets a guest definition

A reader loads the main file and inspects a word expected to have no
definition. A guest definition can point it at a second file. While
that file is missing, the fallback returns the same result. Adding
the file alone also leaves the exported result unchanged. Together
the two edits change the answer in a shared dictionary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.CompilerSpace.Examples

open ImportViews AnswerSearch

inductive File where
  | main | extra
  deriving DecidableEq

inductive Head where
  | named | other
  deriving DecidableEq

def own : Head → List File
  | .named => []
  | .other => [.main]

def guest : Head → List File
  | .named => [.extra]
  | .other => []

def joined (h : Head) := own h ++ guest h

def before : View File File Nat :=
  ⟨fun p => if p = .main then some p else none, fun p => if p = .main then 7 else 99⟩

def after : View File File Nat := {before with resolve := some}

def body (v : Nat) : Definition Bool Nat
  | false => .give v
  | true => .use false fun n => .give (n+1)

def read : Reader Head File File File Nat (Definition Bool Nat) :=
  .call (.inr .main) fun
    | .inr (some (_,v)) => .call (.inl .named) fun
      | .inl (p::_) => .call (.inr p) fun
        | .inr (some (_,k)) => .pure (body k)
        | _ => .pure (body v)
      | _ => .pure (body v)
    | _ => .pure fun _ => .fail

theorem spellings :
    imports own read before = [.main] ∧ imports joined read before = [.main,.extra] ∧
    log read (environment own before) ≠ log read (environment joined before) := by
  decide +kernel

theorem locations :
    (footprint (specialize own read) before).length = 2 ∧
    (footprint (specialize joined read) before).length = 3 ∧
    accepts own read before after = true ∧ accepts joined read before after = false := by
  decide +kernel

/-- This is the completed answer of compiled code, observed under an
arbitrary search order. -/
theorem answer (h : Head → List File) (v : View File File Nat) (n : Nat)
    (source : read.run (environment h v) = body n) (o : Order) (xs : List Nat) :
    (compile ((specialize h read).run v.lookup)).runs o false (.done xs) ↔ xs = [n] := by
  rw [(private_run ..).1,source,Equations.unfold_at]
  simp [compile,body,translate,Code.eval,Search.start,Search.exactList]

theorem paired (o : Order) :
    (compile ((specialize own read).run before.lookup)).runs o false (.done [7]) ∧
    (compile ((specialize joined read).run before.lookup)).runs o false (.done [7]) ∧
    (compile ((specialize own read).run after.lookup)).runs o false (.done [7]) ∧
    (compile ((specialize joined read).run after.lookup)).runs o false (.done [99]) ∧
    ¬ (compile ((specialize joined read).run after.lookup)).runs o false (.done [7]) := by
  rw [answer own before 7 rfl,answer joined before 7 rfl,
    answer own after 7 rfl,answer joined after 99 rfl,answer joined after 99 rfl]
  decide

end Mettapedia.GSLT.Compilation.BottomUp.CompilerSpace.Examples
