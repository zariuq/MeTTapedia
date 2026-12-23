module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSingle

/-!
# Reading an authorized change of representative

Separate the image and the grant from the proof checker. The rule
can be applied to checked presentations without unfolding their source.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Quiet

variable {X Y : Object} {κ : Type} {authorize : Command → κ → Option Quiet}
    (c : Ticket X) (k : κ) (p : Proof)
    (allowed : authorize c.val k = some (.explain p))
    {x y : Pattern}

include allowed in
theorem answer (src : f c.val.first = x) (dst : f c.val.last = y)
    (ok : p.verify Y.stage.provider Y.stage.definition (.conv x y)) :
    (reader Y f authorize).result (Path.single c.val c.property) [k] =
      some (Path.single (.convert x y p) ok) := by
  subst x y
  apply (Reader.once _ c k _).mpr
  refine ⟨⟨[.convert _ _ p],(cons ..).mpr ⟨rfl,ok,(nil ..).mpr rfl⟩,fun _ => rfl⟩,?_,rfl⟩
  change (authorize c.val k).bind _ = _
  rw [allowed,Option.bind_some]
  erw [image,dite_eq_left ok]
  rfl

include allowed in
theorem offered (src : f c.val.first = x) (dst : f c.val.last = y) :
    ((reader Y f authorize).result (Path.single c.val c.property) [k]).isSome ↔
      p.verify Y.stage.provider Y.stage.definition (.conv x y) := by
  subst x y
  rw [← Option.ne_none_iff_isSome,ne_eq,Reader.failed,← ne_eq,Option.ne_none_iff_isSome]
  change ((authorize c.val k).bind (image Y f c.val)).isSome ↔ _
  rw [allowed,Option.bind_some,explanation]

end Quiet

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
