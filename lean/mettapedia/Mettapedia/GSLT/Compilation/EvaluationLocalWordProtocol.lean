import Mettapedia.GSLT.Compilation.EvaluationLocalWordInventory

/-! # The control rules of the emitted local strategy evaluator

The physical headers expose the mode, subject, remaining instructions,
continuation, beta budget and reversed redex history. Finishing a field
and publishing a value are free in the guest budget. A beta answer is
the transfer which consumes a unit and adds the contracted subject.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Protocol
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
private abbrev sym := Atom.symbol
private abbrev v := Atom.var
private def str (s : String) : Atom := .grounded (.string s)
private def form (tag : String) (xs : List Atom) := Atom.expression (.symbol tag :: xs)
private def rule (key : String) (reads : List Atom) (make : Atom) (apart : Option (Atom × Atom) := none) :=
  let check := apart.toList.map (fun (x,y) => form "check" [form "/=" [x,y]])
  form "rule" ([sym ("words." ++ key),form "read" reads] ++ check ++ [form "make" [make]])

def betaFact (n : Beta.Names) := form "w-beta" [str n.application,str n.abstraction]
def tryRule (n : Beta.Names) := Inventory.rootRule n ⟨"mode","first","second","rest","stack","fuel","history"⟩

private def decision (bit polarity : Atom) := form "w-choice" [bit,polarity,v "on",v "off"]
private def test (x h : Atom) := form "w-test" [x,h,v "polarity",v "on",v "off"]
private def predicateRules : List Atom :=
  let yes := decision (sym "yes") (v "polarity")
  let no := decision (sym "no") (v "polarity")
  let applied := form "ap" [v "head",v "args"]
  [rule "test.y" [test applied (v "head")] yes,
   rule "test.n" [test applied (v "other")] no (some (v "head",v "other")),
   rule "test.free" [test (form "fv" [v "name"]) (v "head")] no,
   rule "test.bound" [test (form "bv" [v "index"]) (v "head")] no] ++
    [true,false].flatMap fun when_ =>
      [true,false].map fun hit =>
        let policy := if when_ then "when" else "unless"
        rule (policy ++ (if hit then ".y" else ".n"))
          [decision (sym (if hit then "yes" else "no")) (str policy)] (v (if hit = when_ then "on" else "off"))

private def eval (t stack fuel history : Atom) := form "w-eval" [v "mode",t,stack,fuel,history]
private def ret (t stack fuel history : Atom) := form "w-ret" [t,stack,fuel,history]
private def run (t ops stack fuel history : Atom) := form "w-run" [v "mode",t,ops,stack,fuel,history]
private def contract (t stack fuel history : Atom) := form "w-contract" [v "mode",t,stack,fuel,history]

def rules : List Atom :=
  let stack := v "stack"
  let fuel := v "fuel"
  let history := v "history"
  let term := v "subject"
  let object := form "ap" [v "head",v "args"]
  let cell (x xs : Atom) := form "cell" [x,xs]
  let remaining := v "rest"
  let active := contract term stack (form "s" [fuel]) history
  [rule "enter" [eval object stack fuel history,form "w-plan" [v "mode",v "head",v "ops"]]
      (run object (v "ops") stack fuel history),
   rule "free" [eval (form "fv" [v "name"]) stack fuel history] (ret (form "fv" [v "name"]) stack fuel history),
   rule "bound" [eval (form "bv" [v "index"]) stack fuel history] (ret (form "bv" [v "index"]) stack fuel history),
   rule "end" [run term (sym "nil") stack fuel history] (ret term stack fuel history),
   rule "halt" [ret term (sym "halt") fuel history] (form "w-done" [term,history])] ++ predicateRules ++
  [rule "nonapp" [form "w-beta" [v "app",v "lam"],run object (cell (sym "root") remaining) stack fuel history]
      (run object remaining stack fuel history) (some (v "head",v "app")),
   rule "budget" [contract term stack (sym "z") history] (form "w-pending" [term,history]),
   rule "ask" [active] (form "demand" [sym "w-guest",term]),
   rule "contract" [active,form "answer" [sym "w-guest",term,v "reduct"]]
      (eval (v "reduct") stack fuel (cell term history))]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Protocol
