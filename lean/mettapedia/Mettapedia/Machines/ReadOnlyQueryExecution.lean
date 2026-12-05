module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Certified execution of a read-only query

An execution service is tied to the view at the reached world. It
returns the complete adaptive observation, not only its answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w x

structure Execution {World : Type x} {Key : Type u} {Reply : Type v} (view : World → Key → Reply) where
  observe : {Output : Type w} → World → Program Key Reply Output → Observation Key Reply Output
  exact : ∀ {Output : Type w} (world : World) (query : Program Key Reply Output),
    observe world query = run (view world) query

end Mettapedia.Machines.ReadOnlyQuery
