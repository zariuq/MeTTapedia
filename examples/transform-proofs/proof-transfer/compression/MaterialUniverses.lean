import Mettapedia.Logic.HOL.Embedding.ZFSetUniverseClosure

namespace MaterialUniverses
open Mettapedia.Logic.HOL.Embedding.ZFSetUniverseClosure
abbrev Enclosures := CofinalInaccessibles.{0}

noncomputable def enclosure (enclosures : Enclosures) := univOf enclosures
theorem contains (enclosures : Enclosures) (n : ZFSet.{0}) : n ∈ enclosure enclosures n :=
  mem_univOf enclosures n
theorem powerClosed (enclosures : Enclosures) (n x : ZFSet.{0}) (hx : x ∈ enclosure enclosures n) :
    x.powerset ∈ enclosure enclosures n := (univOf_closed enclosures n).power_mem hx
theorem unionClosed (enclosures : Enclosures) (n x : ZFSet.{0}) (hx : x ∈ enclosure enclosures n) :
    x.sUnion ∈ enclosure enclosures n := (univOf_closed enclosures n).union_mem hx
end MaterialUniverses
