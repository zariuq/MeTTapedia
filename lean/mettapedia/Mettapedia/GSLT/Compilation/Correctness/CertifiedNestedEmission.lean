module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedImages
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveEmission

/-!
# From one source file through complete records to program firings
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers

open Phase (stage offers)
open AuthoredStages.Derived.Ordered (Native.module_image)

def compare (x y : Steps) :=
  transport .rows (configured .presentation x (offers .early))
    (configured .presentation y (offers .late)) shift batch operation

theorem compared :
    compare (selectedSteps (stage .early) .empty) (selectedSteps (stage .late) .empty) := by
  rw [Phase.setup_eq,Phase.setup_eq,Phase.installed_program,Phase.installed_program]
  exact transported

theorem programs (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u ((stage .early).result
      ((install (stage .early) .empty .presentation (offers .early)).provider batch)).program
        operation.start operation.proof operation.finish ∧
    ScopedContexts.fires y w ((stage .late).result
      ((install (stage .late) .empty .presentation (offers .late)).provider sent)).program
        destination.start destination.proof destination.finish :=
  emitted (v := .rows) (c := operation) (stage .early) (stage .late) .empty .empty
    .presentation .presentation (offers .early) (offers .late) shift batch compared u w x y

theorem generated_programs (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u ((stage .early).result (appearance.provider batch)).program
        operation.start operation.proof operation.finish ∧
    ScopedContexts.fires y w ((stage .late).result (receiving.provider generated)).program
        destination.start destination.proof destination.finish := by
  have yes : AuthoredStages.Derived.Ordered.Native.accepts .rows change.image
      (appearance.provider batch) (stage .early).definition
      (receiving.provider generated) (stage .late).definition operation := by
    rw [Phase.installed_program,Phase.installed_program]
    exact AuthoredStages.Derived.Ordered.Native.accepts_iff.mpr fresh
  exact AuthoredStages.Derived.Ordered.Native.module_image _ _ _ _ _ yes _ _ _ _

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers
