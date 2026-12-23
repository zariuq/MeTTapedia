module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Read a closed question independently of its inference article

The source of the request is a scoped, quoted Relay term. The ordinary
function binder denotes abstraction in the presentation; an annotated
function denotes the object language's lambda constructor with a bound
body. Only the latter has an annotation to preserve.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.TheoryQuestion

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

def level : Nat → Pattern
  | 0 => .apply "Base" []
  | n+1 => .apply "Up" [level n]

mutual
def term (limit depth : Nat) : Atom → Except String Pattern
  | .sym "zero" => return .apply "Zero" []
  | .sym label => return .apply label []
  | .gnd (.bool side) => return .apply (if side then "Yes" else "No") []
  | .expr [.sym "idx",.gnd (.int i)] => do
    unless 0 ≤ i && i.toNat < depth do throw "open argument"
    return .bvar i.toNat
  | .expr [.sym "Sort",.gnd (.int i)] => do
    unless 0 ≤ i && i.toNat ≤ limit do throw "level outside article size"
    return .apply "Sort" [level i.toNat]
  | .expr [.sym "Lam",body] => return .lambda none (← term limit (depth+1) body)
  | .expr [.sym "Case",.sym "zero",body] => return .apply "ZeroCase" [← term limit depth body]
  | .expr [.sym "Case",.sym "succ",body] => return .apply "NextCase" [← term limit depth body]
  | .expr [.sym label,a,b] => do
    let x ← term limit depth a
    if label == "Pi" || label == "Sigma" || label == "Lam" then
      return .apply label [x,.lambda none (← term limit (depth+1) b)]
    return .apply label [x,← term limit depth b]
  | .expr (.sym label :: xs) => do
    let op := if label == "succ" then "Succ" else if label == "quote" then "Quote" else label
    return .apply op (← fields limit depth xs)
  | _ => throw "not a closed object-language term"
termination_by structural x => x

def fields (limit depth : Nat) : List Atom → Except String (List Pattern)
  | [] => return []
  | x :: xs => return (← term limit depth x) :: (← fields limit depth xs)
termination_by structural xs => xs
end

def read (limit : Nat) : Atom → Except String (String × List Pattern)
  | .expr (.sym op :: args) => return (op,← fields limit 0 args)
  | _ => throw "expected a judgment"

end Mettapedia.Tools.Formats.MeTTa.TheoryQuestion
