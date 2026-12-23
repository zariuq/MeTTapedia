module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedFibreControls
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveEmission

/-!
# Both bag examples fire in the issued programs

Both programs pass the native ordered comparison. Preserving
the full query provenance distinguishes the mixed pair from the
literal repeated pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags

open Phase (stage offers)
open AuthoredStages.Derived.Ordered (Call)

variable (mixed : Bool)

def destination := change.image.plan.send (operation mixed)

theorem input_query :
    (question .source mixed).Single source.source.language (operation mixed) := by
  refine ⟨if mixed then 3 else 2,Phase.source.query mixed,?_,?_,rfl,rfl⟩ <;>
    cases mixed <;> kernel_reflexivity

theorem output_query :
    (question .receiver mixed).Single target.source.language (destination mixed) := by
  refine ⟨if mixed then 3 else 2,Phase.receiver.query mixed,?_,?_,rfl,rfl⟩ <;>
    cases mixed <;> kernel_reflexivity

theorem criterion :
    Preserved source target merge (selected mixed) (question .source mixed)
      (question .receiver mixed) ↔ Uniform source target merge (selected mixed)
        (question .source mixed) :=
  (carried mixed).proofs_iff (input_query mixed) (output_query mixed) (aligned mixed)

theorem retained :
    Preserved source target merge (selected mixed) (question .source mixed)
      (question .receiver mixed) ↔ mixed = true := by
  rw [criterion]
  cases mixed with
  | false => exact iff_of_false exact.2 (by decide)
  | true => exact iff_of_true exact.1 rfl

def compare (x y : Steps) :=
  transport .rows (configured .presentation x (offers .source))
    (configured .presentation y (offers .receiver)) merge (selected mixed) (operation mixed)

theorem compared :
    compare mixed (selectedSteps (stage .source) .empty) (selectedSteps (stage .receiver) .empty) := by
  rw [Phase.setup_eq,Phase.setup_eq,Phase.installed_program,Phase.installed_program]
  exact issued mixed

theorem programs (u w : Nat → Bool) (x y : ScopedContexts.Reading) :
    ScopedContexts.fires x u ((stage .source).result
      ((install (stage .source) .empty .presentation (offers .source)).provider
        (selected mixed))).program
        (operation mixed).start (operation mixed).proof (operation mixed).finish ∧
    ScopedContexts.fires y w ((stage .receiver).result
      ((install (stage .receiver) .empty .presentation (offers .receiver)).provider
        ((selected mixed).map merge.send))).program
        (destination mixed).start (destination mixed).proof (destination mixed).finish :=
  emitted (v := .rows) (c := operation mixed) (stage .source) (stage .receiver) .empty .empty
    .presentation .presentation (offers .source) (offers .receiver) merge (selected mixed)
    (compared mixed) u w x y

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags
