module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentTransport
public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativePrograms

/-! # Emission of the supplied and transported inference programs -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages.Derived.Ordered
open ModuleGrammar (Files)

variable {m : Change} {v : Native.View} {ps : List Receipt} {c : Call}

theorem emitted {s t : Files String} {i j : Request}
    (X : ModuleAt s i) (Y : ModuleAt t j) (g h : Gate)
    (ok : transport v m (family X.family g) X.definition (family Y.family h) Y.definition ps c)
    (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u (X.result ((family X.family g).provider ps)).program
        c.start c.proof c.finish ∧
    ScopedContexts.fires y w (Y.result ((family Y.family h).provider (ps.map m.send))).program
        (m.image.plan.term c.start) (m.image.plan.proof c.proof) (m.image.plan.term c.finish) :=
  Native.module_image X Y c _ _ (Bool.and_eq_true_iff.mp ok).2 u w x y

namespace Example

open Phase (framework batch provider stage)

theorem programs (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u ((stage .start).result (provider .start)).program
        call.start call.proof call.finish ∧
    ScopedContexts.fires y w ((stage .later).result (provider .later)).program
        destination.start destination.proof destination.finish := by
  have act := transferred
  have shift_ok := act.2
  rw [Phase.carried] at shift_ok
  exact Native.module_image (stage .start) (stage .later) call (provider .start) (provider .later)
    (Native.accepts_iff.mpr shift_ok) u w x y

end Example

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
