module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordProtocol

/-! # Static dependencies of the local evaluator's publication rules

A guard can release a saved continuation. Its two alternatives may only run
more instructions or request a contraction. Value and pending publications
require a matching return or exhausted contraction row at a read port.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
def form (tag : String) (xs : List Atom) := Atom.expression (.symbol tag :: xs)

def branch : Atom → Option (Atom × Atom)
  | .expression [.symbol "w-test",_,_,_,a,b] | .expression [.symbol "w-choice",_,_,a,b] => some (a,b)
  | _ => none

def dynamic : Atom → Bool
  | .expression (.symbol h :: _) => h == "w-run" || h == "w-contract"
  | _ => false

def continuation (reads : List Atom) (a : Atom) := dynamic a ||
  reads.any fun r => (branch r).any (fun (x,y) => a == x || a == y)

def returned : Atom → Option (Atom × Atom)
  | .expression [.symbol "w-ret",v,.symbol "halt",_,h] => some (v,h)
  | _ => none

def exhausted : Atom → Option (Atom × Atom)
  | .expression [.symbol "w-contract",_,t,_,.symbol "z",h] => some (t,h)
  | _ => none

inductive Output where
  | ordinary
  | alternatives (yes no : Atom)
  | done (value history : Atom)
  | pending (subject history : Atom)
  | indirect
  | invalid
  deriving DecidableEq

def view : Atom → Output
  | .expression (.symbol h :: xs) =>
    if h = "w-test" then match xs with | [_,_,_,a,b] => .alternatives a b | _ => .invalid
    else if h = "w-choice" then match xs with | [_,_,a,b] => .alternatives a b | _ => .invalid
    else if h = "w-done" then match xs with | [v,w] => .done v w | _ => .invalid
    else if h = "w-pending" then match xs with | [t,w] => .pending t w | _ => .invalid
    else .ordinary
  | .var _ => .indirect
  | _ => .invalid

def admissible (reads : List Atom) (out : Atom) := match view out with
  | .ordinary => true
  | .alternatives a b => continuation reads a && continuation reads b
  | .done v w => reads.any (fun r => returned r == some (v,w))
  | .pending t w => reads.any (fun r => exhausted r == some (t,w))
  | .indirect => continuation reads out
  | .invalid => false

inductive Cmd where
  | plan (args : List Atom)
  | beta (args : List Atom)
  | transfer (name : String) (reads : List Atom) (output : Atom)
  | apart (name : String) (reads : List Atom) (output x y : Atom)

def Cmd.syntax : Cmd → Atom
  | .plan xs => form "w-plan" xs
  | .beta xs => form "w-beta" xs
  | .transfer key reads out => form "transform" [.symbol key,form "read" reads,form "make" [out]]
  | .apart key reads out x y => form "transform" [.symbol key,form "read" reads,form "check" [form "/=" [x,y]],form "make" [out]]

def Cmd.reads : Cmd → List Atom
  | .plan _ | .beta _ => []
  | .transfer _ xs _ | .apart _ xs _ _ _ => xs

def Cmd.output : Cmd → Atom
  | .plan xs => form "w-plan" xs
  | .beta xs => form "w-beta" xs
  | .transfer _ _ out | .apart _ _ out _ _ => out

def parse : Atom → Option Cmd
  | .expression (.symbol "w-plan" :: xs) => some (.plan xs)
  | .expression (.symbol "w-beta" :: xs) => some (.beta xs)
  | .expression [.symbol "transform",.symbol key,.expression (.symbol "read" :: xs),.expression [.symbol "make",out]] =>
    some (.transfer key xs out)
  | .expression [.symbol "transform",.symbol key,.expression (.symbol "read" :: xs),
       .expression [.symbol "check",.expression [.symbol "/=",x,y]],.expression [.symbol "make",out]] =>
    some (.apart key xs out x y)
  | _ => none

theorem parsed {src cmd} (h : parse src = some cmd) : src = cmd.syntax := by
  unfold parse at h; split at h <;> cases h <;> rfl

def check (rows : List Atom) := rows.all (fun r => (parse r).any (fun c => admissible c.reads c.output))

/-- The state tags of the public local control protocol. Other row heads
include strategy declarations, guest queries, answers and helper stages. -/
def controlTag (h : String) : Bool :=
  ["w-eval","w-run","w-ret","w-test","w-choice","w-contract","w-done","w-pending"].contains h

def staticControl : Atom → Option Bool
  | .expression (.symbol h :: _) => some (controlTag h)
  | _ => none

def isControl (a : Atom) := (staticControl a).getD false

def onePredecessor (c : Cmd) : Bool :=
  staticControl c.output == some false ||
    (c.reads.all (fun r => (staticControl r).isSome) && (c.reads.filter isControl).length == 1)

def checkPredecessors (rows : List Atom) := rows.all (fun r => (parse r).any onePredecessor)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication
