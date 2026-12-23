module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveTransport
public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativePrograms

/-!
# Operational firings of the two installed programs
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL
open AuthoredStages.Derived.Ordered
open ModuleGrammar (Files)
open Paths (Mode)

variable {v : Native.View} {c : Call}

theorem emitted {s t : Files String} {i j : CertifiedStages.Request}
    (X : ModuleAt s i) (Y : ModuleAt t j) (E F : Engine.RelationEnv)
    (m n : Mode) (os : m.Offers) (ts : n.Offers)
    (f : Image m n) (ps : List (Record m))
    (ok : transport v (install X E m os) (install Y F n ts) f ps c)
    (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u (X.result ((install X E m os).provider ps)).program
        c.start c.proof c.finish ∧
    ScopedContexts.fires y w (Y.result ((install Y F n ts).provider (ps.map f.send))).program
        (f.change.image.plan.term c.start) (f.change.image.plan.proof c.proof)
        (f.change.image.plan.term c.finish) :=
  Native.module_image X Y c _ _ (Bool.and_eq_true_iff.mp ok).2 u w x y

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
