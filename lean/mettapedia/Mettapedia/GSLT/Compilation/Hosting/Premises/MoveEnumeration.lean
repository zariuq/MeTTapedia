module

public import Mettapedia.Computability.PrefixEnumeration
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

/-!
# Listing call and return histories

Every finite history occurs in the enumeration, including the
precise address of each citation. Only replay determines whether
its calls, returns and external premises agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open Mettapedia.Computability.PrefixEnumeration

variable {Q V T : Type}
  (requests : Enumeration Q) (values : Enumeration V) (tickets : Enumeration T)

def instructions (d : Nat) :
    List (Mettapedia.Computability.PrefixEnumeration.Reader (Move Q V T)) :=
  [value Move.enter ⋆ tickets.read d,
   value Move.test,
   value Move.push ⋆ requests.read d,
   value Move.yield ⋆ values.read d,
   value Move.pop ⋆ values.read d,
   value Move.cite ⋆ number ⋆ requests.read d ⋆ values.read d]

def readMove : Family (Move Q V T)
  | 0 => empty
  | d+1 => branch (instructions requests values tickets d)

def moves : Enumeration (Move Q V T) where
  read := readMove requests values tickets
  complete k := by
    have split (d) : readMove requests values tickets (d+1) = branch (instructions requests values tickets d) := rfl
    cases k with
    | enter t => exact offers.select split 0 ((offers.single _).app (tickets.complete t))
    | test => exact offers.select split 1 (offers.single _)
    | push q => exact offers.select split 2 ((offers.single _).app (requests.complete q))
    | yield v => exact offers.select split 3 ((offers.single _).app (values.complete v))
    | pop v => exact offers.select split 4 ((offers.single _).app (values.complete v))
    | cite i q v =>
      exact offers.select split 5
        ((((offers.single _).app (offers.numbered i)).app (requests.complete q)).app (values.complete v))

def histories : Enumeration (List (Move Q V T)) :=
  (moves requests values tickets).lists

#print axioms histories

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
