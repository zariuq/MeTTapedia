module

public import Mettapedia.Languages.Lean.Spec.NestedNameBoundary
public import Mettapedia.Languages.Lean.Spec.NestedAdmission
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Acceptance after the name-search bound

The same public interfaces are checked after raising only the bound.
The first derivation establishes the history. The second verifies
the single nested source in that history and its projected equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.NameControl

set_option maxRecDepth 8192 in
theorem replay :
    checkExpansion (base 256) [] [emptyDecl] (result 256) 257 true .strictNeverZero = .ok () := by
  with_unfolding_all rfl

theorem separation :
    TypedEnvExt true .strictNeverZero {} (Env.empty,fun _ => False) (base 256,rules) ∧
    check (base 256) [] [emptyDecl] tree 256 true .strictNeverZero = .error .exhausted ∧
    (∀ g ≥ 257, check (base 256) [] [emptyDecl] tree g true .strictNeverZero = .ok (.ok (result 256))) ∧
    Checked true .strictNeverZero (base 256) rules 257 tree (result 256) := by
  have success := check_iff.mpr ⟨difference.2.1,replay⟩
  refine ⟨installed _,?_,fun _ le => check_ok_mono le success,
    complete.certify (fun _ h => nomatch h) replay⟩
  rw [check,difference.1]
  rfl

end Mettapedia.Languages.Lean.Spec.Nested.NameControl
