module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader

/-!
# Named views of scoped inference articles

The inner term language counts lexical binders from the inside.
The outer sequent uses distinct nominal slots. Do not mix the two.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.NamedArticles

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)

-- The generic reader accepts named binders. Transform prints an
-- object's bound occurrences as ^0, ^1, ... and context names as @n.
-- Use a separate, reserved alphabet only for the former.
mutual
def named (depth : Nat) : Atom → Except String Atom
  | .sym x => do
    if x.startsWith "_slot" then throw "reserved binder name"
    if x.startsWith "^" then
      let some i := (x.drop 1).toString.toNat? | throw "bad index"
      unless i < depth && x == s!"^{i}" do throw "dangling index"
      return .sym s!"_slot{depth-i-1}"
    return .sym x
  | .expr [.sym "lam",body] => return .expr [.sym s!"_slot{depth}.", ← named (depth+1) body]
  | .expr fields => return .expr (← namedFields depth fields)
  | other => return other
termination_by structural a => a
def namedFields (depth : Nat) : List Atom → Except String (List Atom)
  | [] => return []
  | a :: xs => return (← named depth a) :: (← namedFields depth xs)
termination_by structural xs => xs
end

end Mettapedia.Tools.Formats.GSLT.NamedArticles
