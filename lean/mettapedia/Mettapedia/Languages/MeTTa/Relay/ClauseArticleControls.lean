module

public import Mettapedia.Languages.MeTTa.Relay.ClauseArticle
meta import Mettapedia.Languages.MeTTa.Relay.ClauseArticle

/-!
The four-line mixed-clause example. Changing just the final fact
invalidates a refutation and admits a two-element structure.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle

open Mettapedia.Logic.LP.ClauseModels.Addressed

namespace Example

def alphabet : Alphabet :=
  ⟨[("f",1),("g",1),("a",0),("b",0)], [("p",1),("t",1)]⟩

def roots (last : String) : Inputs :=
  [(1,[(true,.node "eq" [.node "f" [.slot 0],.node "g" [.slot 0]]),
       (true,.node "t" [.slot 0])]),
   (0,[(false,.node "p" [.node "f" [.node "a" []]])]),
   (0,[(true,.node "p" [.node "g" [.node "a" []]])]),
   (0,[(false,.node "t" [.node last []])])]

def proof : List Instruction :=
  [.superpose 0 0 false 1 0 [1], .resolve 0 1 3 0,
   .superpose 5 0 false 1 0 [1], .resolve 2 0 6 0]

def separation : Diagram :=
  ⟨2, [("f",[0,0]),("g",[1,0]),("a",[0]),("b",[1])],
      [("p",[false,true]),("t",[true,false])]⟩

#guard refutes alphabet (roots "a") proof
#guard !refutes alphabet (roots "b") proof
#guard !refutes alphabet (roots "a") (.superpose 0 0 false 1 0 [0] :: proof.tail)
#guard !refutes alphabet (roots "a") (.superpose 5 0 false 1 0 [1] :: proof.tail)
#guard satisfies alphabet (roots "b") separation
#guard !satisfies alphabet (roots "a") separation
#guard !satisfies alphabet (roots "b") {separation with size := 1}
#guard !satisfies alphabet [(0,[(true,.node "p" [.slot 0])])] separation

end Example

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle
