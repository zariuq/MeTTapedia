module

public import Mettapedia.Machines.ForeignCall.Session

/-!
# Small failures at a handoff

The question `stuck` returns the syntax of that very call twice.
Delivering these occurrences as values is observably different from
asking the printed question twice more. An empty first visit to a
stream is also distinguished from definitive absence.
-/

@[expose] public section

namespace Mettapedia.Machines.ForeignCall.Controls

inductive Ask where
  | stuck | scan | page2 | endOfScan | sample | tick | error
  deriving DecidableEq

inductive Value where
  | syntaxOf (q : Ask)
  | number (n : ℕ)
  deriving DecidableEq

abbrev Expr := Term Value Ask
abbrev Log := Item Value Ask

def host : Host Value Ask ℕ Ask
  | .stuck, w => ⟨w,[.stuck],.page [.syntaxOf .stuck,.syntaxOf .stuck] none⟩
  | .scan, w => ⟨w,[.scan],.page [] (some .page2)⟩
  | .page2, w => ⟨w,[.page2],.page [.number 7,.number 7] (some .endOfScan)⟩
  | .endOfScan, w => ⟨w,[.endOfScan],.page [] none⟩
  | .sample, w => ⟨w,[.sample],.page [.number w] none⟩
  | .tick, w => ⟨w + 1,[.tick],.page [.number w] none⟩
  | .error, w => ⟨w,[.tick],.failure .error⟩

def general (e : Expr) (world : ℕ := 0) : General Value Ask ℕ Ask :=
  ⟨world,[e],[]⟩

def run (n : ℕ) (e : Expr) := Session.run (Term.reduce host) n (general e)

def forgetMark : Value → Expr
  | .syntaxOf q => .request q .empty
  | .number n => .ready (.number n)

theorem doubled :
    (run 12 (.bind (.request .stuck .empty) .ready)).history =
      [.effect .stuck,.answer (.syntaxOf .stuck),.answer (.syntaxOf .stuck)] ∧
    (run 12 (.bind (.request .stuck .empty) forgetMark)).history =
      [.effect .stuck,.effect .stuck,.answer (.syntaxOf .stuck),.answer (.syntaxOf .stuck),
       .effect .stuck,.answer (.syntaxOf .stuck),.answer (.syntaxOf .stuck)] := by decide

theorem pending_is_not_empty :
    let first := run 1 (.request .scan (.ready (.number 99)))
    first.history = [.effect .scan] ∧ first.work.length = 1 ∧
    (Session.run (Term.reduce host) 8 first).history =
      [.effect .scan,.effect .page2,.answer (.number 7),.answer (.number 7),.effect .endOfScan] ∧
    (run 2 (.request .endOfScan (.ready (.number 99)))).history =
      [.effect .endOfScan,.answer (.number 99)] := by decide

def pair : Expr := .either (.request .tick .empty) (.request .sample .empty)

def cut := Session.run (machine host) 2 (enter (general pair))

theorem resume_committed :
    (Session.run (Term.reduce host) 4 (resume cut)).history =
      [.effect .tick,.answer (.number 0),.effect .sample,.answer (.number 1)] ∧
    (Session.run (Term.reduce host) 8 (general pair cut.world)).world = 2 := by decide

theorem failure_cuts_choices :
    (run 3 (.either (.request .error (.ready (.number 88))) (.ready (.number 99)))).history =
      [.effect .tick,.failure .error] := by decide

/-- Looking only at the writes would not detect that the query already
selected the answer in the old world. -/
theorem late_read :
    let old := run 1 (.request .sample .empty)
    (Session.run (Term.reduce host) 2 {old with world := 1}).history =
      [.effect .sample,.answer (.number 0)] ∧
    (Session.run (Term.reduce host) 2 (general (.request .sample .empty) 1)).history =
      [.effect .sample,.answer (.number 1)] := by decide

end Mettapedia.Machines.ForeignCall.Controls
