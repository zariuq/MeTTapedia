module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPublicationRules

/-! # Emission of the three named-field controller transfers

A register assignment applies to the whole transfer. The argument held in a
saved frame has one hole at the selected field. The other argument registers,
outer mode, suffix and stack link survive throughout a subsidiary call.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Publication (form)
def str (s : String) : Atom := .grounded (.string s)
def cells (xs : List Atom) := xs.foldr (fun x tail => form "cell" [x,tail]) (.symbol "nil")

inductive Action where | push | pop | guardField
  deriving DecidableEq, Repr

def Action.label (a : Action) (ordinal slot : Nat) :=
  let prefix_ := match a with | .push => "words.push." | .pop => "words.pop." | .guardField => "words.guard."
  prefix_ ++ toString ordinal ++ "." ++ toString slot

/-- Variables used by the templates. A decimal register names a sibling;
the protocol registers have distinct, nonnumeric names. -/
structure Data where
  mode : Atom
  rest : Atom
  stack : Atom
  fuel : Atom
  history : Atom
  child : Atom
  value : Atom
  subsidiary : Atom
  expected : Atom
  polarity : Atom
  visit : Atom
  sibling : Nat → Atom

def registers (σ : String → Atom) : Data :=
  ⟨σ "mode",σ "remaining",σ "stack",σ "fuel",σ "history",σ "child",σ "value",
   σ "subsidiary",σ "expected",σ "polarity",σ "visit",fun i => σ (toString i)⟩

def wrap (p : TermParam) (child : Atom) := match p with
  | .simple .. => child
  | _ => form "lam" [.symbol "none",child]

def object (head : String) (args : List Atom) := form "ap" [str head,cells args]

def filled (g : GrammarRule) (i : Fin g.params.length) (siblings : Nat → Atom) (atField : Atom) :=
  object g.label ((List.finRange g.params.length).map fun j => if j = i then atField else siblings j.val)

def state (m t ops k f w : Atom) := form "w-run" [m,t,ops,k,f,w]

def inputsOutputs (a : Action) (g : GrammarRule) (i : Fin g.params.length) (d : Data) : Atom × Atom :=
  let field := str (g.params.get i).bodyName
  let old := filled g i d.sibling (wrap (g.params.get i) d.child)
  let frame := form "w-frame" [d.mode,field,filled g i d.sibling (.symbol "hole"),d.rest,d.stack]
  let run (t ops : Atom) := state d.mode t ops d.stack d.fuel d.history
  let cons (x xs : Atom) := form "cell" [x,xs]
  match a with
  | .push => (run old (cons (form "visit" [d.subsidiary,field]) d.rest),form "w-eval" [d.subsidiary,d.child,frame,d.fuel,d.history])
  | .pop => (form "w-ret" [d.value,frame,d.fuel,d.history],run (filled g i d.sibling (wrap (g.params.get i) d.value)) d.rest)
  | .guardField =>
    (run old (cons (form "w-guard" [d.polarity,field,d.expected,d.visit]) d.rest),
     form "w-test" [d.child,d.expected,d.polarity,run old (cons d.visit d.rest),run old d.rest])

def transfer (label : String) (ports : Atom × Atom) :=
  form "transform" [.symbol label,form "read" [ports.1],form "make" [ports.2]]

def schema (a : Action) (g : GrammarRule) (ordinal : Nat) (i : Fin g.params.length) :=
  transfer (a.label ordinal i.val) (inputsOutputs a g i (registers Atom.var))

def port (g : GrammarRule) (ordinal : Nat) (i : Fin g.params.length) :=
  [Action.push,.pop,.guardField].map (fun a => schema a g ordinal i)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules
